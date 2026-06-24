#!/usr/bin/env python3
"""
视频处理工具 - 重构版
功能：画中画、视频套框、横转竖、流水线串联
GPU加速：NVENC H264/H265
UI框架：customtkinter（现代圆角风格）
"""
import os, sys, subprocess, json, time, re, threading
import tkinter as tk
from tkinter import filedialog, messagebox, ttk
import numpy as np

# 现代UI框架
try:
    import customtkinter as ctk
    ctk.set_appearance_mode("dark")
    ctk.set_default_color_theme("blue")
    HAS_CTK = True
except ImportError:
    HAS_CTK = False
    print("⚠️ customtkinter 未安装，使用默认UI")

# 拖拽支持
try:
    import tkinterdnd2
    HAS_DND = True
except ImportError:
    HAS_DND = False
    print("⚠️ tkinterdnd2 未安装，拖拽功能不可用")

# ═══════════════════════════════════════
#  颜色常量（Dieter Rams × Tadao Ando 深色主题）
# ═══════════════════════════════════════
#  Design Tokens — VideoCraft Web Style
# ═══════════════════════════════════════
C = {
    # Backgrounds (darkest → lightest)
    "bg": "#06080c",            # 最深背景
    "bg1": "#0a0e14",          # 主背景
    "bg2": "#111822",          # 次背景
    "card": "#111822",         # 卡片表面
    "card_border": "#2a3545",  # 卡片边框
    "input": "#0d1117",        # 输入框背景
    "btn": "#1a2332",          # 按钮背景
    "btn_hover": "#222d3d",    # 按钮悬停
    # Accent colors
    "primary": "#4c9aff",       # 冷蓝高亮
    "primary_dark": "#3d7fd4",  # 深蓝
    "primary_light": "#0d1a2a", # 蓝调微光
    "primary_glow": "rgba(76,154,255,0.15)",  # 蓝色辉光
    "hover": "#3A3A3C",
    "success": "#4ecdc4",       # 翠绿成功
    "success_dark": "#3dbdb5",
    "warning": "#f0a500",       # 琥珀警告
    "warning_dark": "#d49200",
    "danger": "#ff6b6b",        # 珊瑚红危险
    "danger_dark": "#e05555",
    # Text (brightest → dimmest)
    "text": "#f0f4f8",          # 最亮文字
    "text1": "#c8d6e5",         # 主文字
    "text2": "#7a8a9e",         # 次要文字
    "text3": "#4a5568",         # 弱化文字
    # Borders & Code
    "border": "#2a3545",        # 边框分割线
    "border_focus": "#4c9aff",  # 聚焦边框
    "code_bg": "#0d1117",       # 代码区背景
    "code_fg": "#8b949e",       # 代码区前景
    # Scrollbar
    "scroll": "#2a3545",        # 滚动条
    "scroll_hover": "#3a4a5a",  # 滚动条悬停
    # Dropdown
    "dropdown": "#1a2332",      # 下拉菜单背景
    "dropdown_hover": "#222d3d", # 下拉菜单悬停
}

VIDEO_EXTS = ('.mp4', '.mkv', '.avi', '.flv', '.ts')

def _natural_sort_key(s):
    """自然排序：第1集 < 第02集 < 第12集"""
    import re as _re
    return [int(c) if c.isdigit() else c.lower() for c in _re.split(r'(\d+)', str(s))]


class VideoProcessor:
    """综合视频处理工具（重构版）"""

    def __init__(self, root):
        self.root = root
        self.root.title("视频处理工具")
        # 自适应屏幕分辨率（占屏幕90%）
        sw = root.winfo_screenwidth()
        sh = root.winfo_screenheight()
        w = min(1440, int(sw * 0.92))
        h = min(900, int(sh * 0.88))
        x = (sw - w) // 2
        y = (sh - h) // 2
        root.geometry(f"{w}x{h}+{x}+{y}")
        root.minsize(900, 560)

        self._init_drag_drop()
        self.root.configure(bg=C["bg"])

        self.ffmpeg = self._find_ffmpeg()
        self.gpu = self._check_gpu()
        self._processing = False
        self._cancel = False
        self._total_duration = 0
        self._encode_start_time = 0
        self._current_proc = None

        self._config_path = os.path.join(os.path.dirname(os.path.abspath(__file__)), "video_processor_config.json")

        # ═══ 统一视频列表（所有模式共享）═══
        self.videos = []           # 视频文件路径列表
        self.folder_groups = []    # [{"name": "文件夹名", "videos": [路径]}]
        self.folder_name = None    # 当前导入的文件夹名

        # ═══ 模式特定设置 ═══
        # 套框
        self.frame_template = None
        self.frame_roi = None
        self.frame_rotation = 0
        # 画中画
        self.pip_template = None
        self.pip_regions = {}
        self.pip_left_files = []   # 左装饰视频
        self.pip_right_files = []  # 右装饰视频
        # 横转竖
        self.rotate_dir = tk.StringVar(value="cw")
        # 片头片尾
        self.intro_video = None
        self.outro_video = None

        # 已处理标记
        self.processed_videos = set()

        # 码率模式
        self.bitrate_mode = tk.StringVar(value="percent")  # fixed / percent
        self.bitrate_percent = tk.StringVar(value="95")

        # 分割设置
        self.split_mode = tk.StringVar(value="time")  # time / size / segments
        self.split_duration = tk.StringVar(value="600")  # 秒
        self.split_size = tk.StringVar(value="500")  # MB
        self.split_segments = tk.StringVar(value="2")

        # 合并设置（无额外参数，用现有merge_var/merge_count）

        self._build()
        self._load_config()

    # ═══════════════════════════════════════
    #  FFmpeg / GPU 检测
    # ═══════════════════════════════════════
    def _find_ffmpeg(self):
        for p in ["ffmpeg", r"C:\Program Files\FFmpeg\bin\ffmpeg.exe",
                  r"C:\ffmpeg\bin\ffmpeg.exe", r"C:\Program Files\ffmpeg\bin\ffmpeg.exe"]:
            try:
                subprocess.run([p, "-version"], capture_output=True, timeout=5)
                return p
            except:
                continue
        return "ffmpeg"

    def _check_gpu(self):
        try:
            r = subprocess.run([self.ffmpeg, "-encoders"], capture_output=True, text=True, errors="replace", timeout=5)
            return "hevc_nvenc" in r.stdout
        except:
            return False

    def _get_video_info(self, path):
        # 缓存机制：避免重复调用 ffprobe
        if not hasattr(self, '_video_info_cache'):
            self._video_info_cache = {}
        cache_key = os.path.abspath(path)
        if cache_key in self._video_info_cache:
            return self._video_info_cache[cache_key]
        
        try:
            ffprobe = self.ffmpeg.replace("ffmpeg", "ffprobe") if "ffmpeg" in self.ffmpeg else "ffprobe"
            r = subprocess.run(
                [ffprobe, "-v", "quiet", "-print_format", "json",
                 "-analyzeduration", "5000000", "-probesize", "5000000",
                 "-show_streams", "-show_format", path],
                capture_output=True, text=True, errors="replace", timeout=30
            )
            if r.returncode != 0:
                print(f"[DEBUG] ffprobe失败: {ffprobe} {path}")
                print(f"[DEBUG] stderr: {r.stderr[:200] if r.stderr else 'empty'}")
                return {}
            # 修复Windows路径反斜杠导致的JSON解析错误
            stdout = r.stdout.replace('\\', '/')
            data = json.loads(stdout)
            info = {}
            fmt = data.get("format", {})
            if fmt.get("duration"):
                info["duration"] = float(fmt["duration"])
            for s in data.get("streams", []):
                if s.get("codec_type") == "video":
                    if s.get("width"): info["width"] = int(s["width"])
                    if s.get("height"): info["height"] = int(s["height"])
                    if s.get("r_frame_rate"):
                        try:
                            num, den = s["r_frame_rate"].split("/")
                            info["fps"] = f"{int(num)/int(den):.2f}" if int(den) > 0 else s["r_frame_rate"]
                        except:
                            info["fps"] = s["r_frame_rate"]
                    info["pix_fmt"] = s.get("pix_fmt", "yuv420p")
                    break
            # 提取码率
            br = fmt.get("bit_rate") or ""
            if not br:
                for s in data.get("streams", []):
                    if s.get("codec_type") == "video" and s.get("bit_rate"):
                        br = s["bit_rate"]; break
            if br:
                try: info["bitrate"] = int(br) // 1000  # kbps
                except: pass
            # 缓存结果
            self._video_info_cache[cache_key] = info
            return info
        except Exception as e:
            print(f"[DEBUG] _get_video_info异常: {e}")
            return {}

    def _get_target_bitrate(self, vpath):
        """根据码率模式返回目标码率(kbps)"""
        if self.bitrate_mode.get() == "percent":
            try:
                pct = float(self.bitrate_percent.get())
            except:
                pct = 100.0
            info = self._get_video_info(vpath)
            src_br = info.get("bitrate", 0)
            if src_br > 0:
                return int(src_br * pct / 100)
            # fallback to fixed
        return int(self.bitrate_var.get())

    def _get_real_duration(self, path):
        """获取视频真实时长，自动检测并修正多流时长异常"""
        try:
            ffprobe = self.ffmpeg.replace("ffmpeg", "ffprobe") if "ffmpeg" in self.ffmpeg else "ffprobe"
            r = subprocess.run(
                [ffprobe, "-v", "error", "-show_entries", 
                 "stream=codec_type,duration",
                 "-show_entries", "format=duration",
                 "-of", "json", path],
                capture_output=True, text=True, errors="replace", timeout=10
            )
            if r.returncode == 0:
                data = json.loads(r.stdout)
                fmt_dur = float(data.get("format", {}).get("duration", 0))
                audio_durs = []
                video_durs = []
                for s in data.get("streams", []):
                    d = float(s.get("duration", 0))
                    if d > 0:
                        if s.get("codec_type") == "audio":
                            audio_durs.append(d)
                        elif s.get("codec_type") == "video":
                            video_durs.append(d)

                # 如果视频时长远大于音频时长（>2倍），说明视频流损坏，用音频时长
                if audio_durs and video_durs:
                    v_dur = min(video_durs)
                    a_dur = min(audio_durs)
                    if v_dur > a_dur * 2:
                        self._log(f"  ⚠️ 视频流时长异常({v_dur:.0f}s vs 音频{a_dur:.0f}s)，使用音频时长")
                        return a_dur
                    return v_dur

                # 只有时长数据可用
                if fmt_dur > 0:
                    return fmt_dur
                if video_durs:
                    return min(video_durs)
                if audio_durs:
                    return min(audio_durs)
        except:
            pass
        return self._get_video_info(path).get("duration", 0)

    # ═══════════════════════════════════════
    #  动画系统
    # ═══════════════════════════════════════

    def _animate_button_click(self, btn, original_color, flash_color="#ffffff"):
        """按钮点击闪光动效"""
        if not HAS_CTK:
            return
        try:
            btn.configure(fg_color=flash_color)
            self.root.after(80, lambda: btn.configure(fg_color=original_color))
        except:
            pass

    def _animate_progress(self, target_pct, duration=500):
        """进度条平滑动画"""
        if not hasattr(self, 'progress'):
            return
        current = self.progress["value"]
        diff = target_pct - current
        steps = max(1, int(duration / 30))
        step = diff / steps

        def _step(i=0):
            if i < steps:
                self.progress["value"] = current + step * (i + 1)
                self.root.after(30, lambda: _step(i + 1))
            else:
                self.progress["value"] = target_pct
        _step()

    def _animate_loading_dots(self, label, base_text="处理中"):
        """加载动画 - 跳动的点"""
        if not hasattr(self, '_loading_frame'):
            self._loading_frame = 0
        self._loading_frame += 1
        dots = "." * (self._loading_frame % 4)
        try:
            label.configure(text=f"{base_text}{dots}")
        except:
            pass
        if hasattr(self, '_loading_active') and self._loading_active:
            self.root.after(400, lambda: self._animate_loading_dots(label, base_text))

    def _start_loading(self, label, text="处理中"):
        """启动加载动画"""
        self._loading_active = True
        self._animate_loading_dots(label, text)

    def _stop_loading(self, label, final_text="完成"):
        """停止加载动画"""
        self._loading_active = False
        try:
            label.configure(text=final_text)
        except:
            pass

    def _animate_pulse(self, widget, color1, color2, count=6):
        """脉冲闪烁动效"""
        if count <= 0:
            try:
                widget.configure(fg_color=color1)
            except:
                pass
            return
        try:
            widget.configure(fg_color=color2)
            self.root.after(200, lambda: self._animate_pulse(widget, color1, color2, count - 1))
        except:
            pass

    def _create_loading_spinner(self, parent, size=24):
        """创建旋转加载动画（Canvas绘制）"""
        canvas = tk.Canvas(parent, width=size, height=size,
                          bg=C["card"], highlightthickness=0)
        canvas.pack(side=tk.LEFT, padx=4)
        self._spinner_angle = 0
        self._spinner_canvas = canvas

        def _draw():
            if not hasattr(self, '_spinner_active') or not self._spinner_active:
                return
            canvas.delete("all")
            angle = self._spinner_angle
            # 画8个圆点，渐变透明度
            import math
            for i in range(8):
                a = (angle + i * 45) * math.pi / 180
                x = size/2 + (size/2 - 4) * 0.8 * math.cos(a)
                y = size/2 + (size/2 - 4) * 0.8 * math.sin(a)
                opacity = int(255 * (1 - i / 8))
                color = f"#{opacity:02x}{opacity:02x}{min(255, opacity+80):02x}"
                r = max(2, 3 - i * 0.3)
                canvas.create_oval(x-r, y-r, x+r, y+r, fill=color, outline="")
            self._spinner_angle = (self._spinner_angle + 20) % 360
            self.root.after(50, _draw)

        self._spinner_active = True
        _draw()
        return canvas

    def _stop_spinner(self):
        """停止旋转动画"""
        self._spinner_active = False

    # ═══════════════════════════════════════
    #  UI 构建
    # ═══════════════════════════════════════

    def _configure_label(self, label, **kwargs):
        """兼容 CTkLabel 和 tk.Label 的 configure"""
        if isinstance(label, ctk.CTkLabel) if HAS_CTK else False:
            if "fg" in kwargs:
                kwargs["text_color"] = kwargs.pop("fg")
        else:
            if "text_color" in kwargs:
                kwargs["fg"] = kwargs.pop("text_color")
        label.configure(**kwargs)

    def _btn(self, parent, text, command, color="primary", width=None, **kw):
        """创建统一风格的 CTk 按钮（带 fallback）"""
        color_map = {
            "primary": (C["primary"], C["primary_dark"]),
            "success": (C["success"], C["success_dark"]),
            "danger": (C["danger"], C["danger_dark"]),
            "warning": (C["warning"], C["warning_dark"]),
            "btn": (C["btn"], C["btn_hover"]),
        }
        fg, hover = color_map.get(color, (C["btn"], C["btn_hover"]))
        if HAS_CTK:
            kw.setdefault("corner_radius", 6)
            kw.setdefault("font", ("Microsoft YaHei UI", 11))
            if width:
                kw["width"] = width
            return ctk.CTkButton(parent, text=text, command=command,
                                 fg_color=fg, hover_color=hover, **kw)
        else:
            return tk.Button(parent, text=text, command=command,
                             font=("Microsoft YaHei UI", 10),
                             bg=fg, fg="white" if color != "btn" else C["text1"],
                             activebackground=hover, relief="flat",
                             padx=10, pady=4, cursor="hand2")

    def _card(self, parent, **kwargs):
        """创建带边框的卡片容器（customtkinter圆角风格）"""
        if HAS_CTK:
            # customtkinter: 自带圆角和边框
            card = ctk.CTkFrame(parent, fg_color=C["card"],
                               border_color=C["card_border"],
                               border_width=1,
                               corner_radius=10)
            card.pack(fill=kwargs.get("fill", tk.X),
                     expand=kwargs.get("expand", False),
                     pady=kwargs.get("pady_pack", (0, 8)))
            # 内容容器
            inner = ctk.CTkFrame(card, fg_color="transparent")
            inner.pack(fill=tk.BOTH, expand=True,
                      padx=kwargs.get("padx", 14),
                      pady=kwargs.get("pady", 12))
            return inner
        else:
            # fallback: tkinter 模拟
            outer = tk.Frame(parent, bg=C["card_border"], padx=1, pady=1)
            inner = tk.Frame(outer, bg=C["card"], padx=kwargs.get("padx", 12),
                             pady=kwargs.get("pady", 10))
            inner.pack(fill=kwargs.get("fill", tk.X), expand=kwargs.get("expand", False))
            outer.pack(fill=kwargs.get("fill", tk.X), expand=kwargs.get("expand", False),
                       pady=kwargs.get("pady_pack", (0, 6)))
            return inner

    def _init_ttk_styles(self):
        """初始化深色主题 ttk 样式（VideoCraft Web 风格）"""
        style = ttk.Style()
        style.theme_use("clam")
        # 进度条 — 蓝色渐变风格
        style.configure("Dark.Horizontal.TProgressbar",
                        background=C["primary"], troughcolor=C["border"],
                        borderwidth=0, lightcolor=C["primary"],
                        darkcolor=C["primary"])
        # 下拉框 — 深色风格
        style.configure("TCombobox",
                        fieldbackground=C["input"], background=C["btn"],
                        foreground=C["text"], bordercolor=C["border"],
                        arrowcolor=C["text2"])
        style.map("TCombobox",
                  fieldbackground=[("readonly", C["input"])],
                  foreground=[("readonly", C["text"])])
        # 滚动条
        style.configure("TScrollbar",
                        background=C["scroll"], troughcolor=C["bg"],
                        borderwidth=0, arrowcolor=C["text3"])
        style.map("TScrollbar",
                  background=[("active", C["scroll_hover"])])

    def _build(self):
        self._init_ttk_styles()
        # Root background — 最深色
        self.root.configure(bg=C["bg"])

        # ═══════════════════════════════════════
        #  顶部工具栏（参考网页 Header 设计）
        #  网页设计: Logo图标 + 标题 + 副标题 + 右侧状态
        # ═══════════════════════════════════════
        toolbar = tk.Frame(self.root, bg=C["bg2"], padx=12, pady=6)
        toolbar.pack(fill=tk.X)

        # Logo图标（参考网页 .header-logo-icon）
        logo_icon = tk.Frame(toolbar, bg=C["primary"], width=36, height=36)
        logo_icon.pack(side=tk.LEFT, padx=(0, 12))
        logo_icon.pack_propagate(False)
        tk.Label(logo_icon, text="V", font=("Consolas", 16, "bold"),
                 bg=C["primary"], fg="white").pack(expand=True)

        # 标题 + 副标题（参考网页 .header-logo-text）
        title_frame = tk.Frame(toolbar, bg=C["bg2"])
        title_frame.pack(side=tk.LEFT, padx=(0, 24))
        tk.Label(title_frame, text="VideoCraft", font=("Microsoft YaHei UI", 14, "bold"),
                 bg=C["bg2"], fg=C["text"]).pack(anchor="w")
        tk.Label(title_frame, text="视频处理工具", font=("Microsoft YaHei UI", 9),
                 bg=C["bg2"], fg=C["text3"]).pack(anchor="w")

        # 核心操作按钮（参考网页 .header-nav）
        if HAS_CTK:
            ctk.CTkButton(toolbar, text="添加文件", font=("Microsoft YaHei UI", 11),
                         fg_color=C["primary"], hover_color=C["primary_dark"],
                         corner_radius=6, width=80, height=30,
                         command=self._add_videos).pack(side=tk.LEFT, padx=3)
            ctk.CTkButton(toolbar, text="导入文件夹", font=("Microsoft YaHei UI", 11),
                         fg_color=C["btn"], hover_color=C["btn_hover"],
                         corner_radius=6, width=90, height=30,
                         command=self._import_folder).pack(side=tk.LEFT, padx=3)

        # 旋转加载器（处理中显示）
        self.header_spinner = self._create_loading_spinner(toolbar, size=24)
        self._spinner_active = False

        # 右侧GPU状态（参考网页 .hero-badge）
        gpu_txt = "NVENC Ready" if self.gpu else "CPU Only" 
        if HAS_CTK:
            ctk.CTkLabel(toolbar, text=gpu_txt, font=("Consolas", 10),
                        fg_color=C["success"] if self.gpu else C["warning"],
                        text_color="#111111", corner_radius=10,
                        padx=10, pady=3).pack(side=tk.RIGHT, padx=8)
        else:
            tk.Label(toolbar, text=gpu_txt, font=("Consolas", 10),
                     bg=C["success"] if self.gpu else C["warning"], fg="#111111",
                     padx=10, pady=3).pack(side=tk.RIGHT, padx=8)

        # 分割线
        tk.Frame(self.root, bg=C["border"], height=1).pack(fill=tk.X)

        # ═══════════════════════════════════════
        #  源信息区（参考网页 .hero-stats 设计）
        #  网页设计: 水平排列的统计项，等宽字体
        # ═══════════════════════════════════════
        source_frame = tk.Frame(self.root, bg=C["bg1"], padx=12, pady=4)
        source_frame.pack(fill=tk.X)

        # 源文件信息
        src_col = tk.Frame(source_frame, bg=C["bg1"])
        src_col.pack(side=tk.LEFT, padx=(0, 24))
        tk.Label(src_col, text="源文件", font=("Microsoft YaHei UI", 8),
                 bg=C["bg1"], fg=C["text3"]).pack(anchor="w")
        self.source_info_label = tk.Label(src_col, text="未选择",
                                          font=("Consolas", 10), bg=C["bg1"], fg=C["text2"])
        self.source_info_label.pack(anchor="w")

        # 输出目录
        out_col = tk.Frame(source_frame, bg=C["bg1"])
        out_col.pack(side=tk.LEFT, fill=tk.X, expand=True)
        tk.Label(out_col, text="输出目录", font=("Microsoft YaHei UI", 8),
                 bg=C["bg1"], fg=C["text3"]).pack(anchor="w")
        out_row = tk.Frame(out_col, bg=C["bg1"])
        out_row.pack(fill=tk.X, pady=(2, 0))
        self.out_dir = tk.StringVar(value=r"E:\视频")
        if HAS_CTK:
            ctk.CTkEntry(out_row, textvariable=self.out_dir, font=("Consolas", 10),
                        fg_color=C["input"], text_color=C["text"],
                        border_color=C["border"], corner_radius=4,
                        height=26).pack(side=tk.LEFT, fill=tk.X, expand=True)
            ctk.CTkButton(out_row, text="浏览", font=("Microsoft YaHei UI", 9),
                         fg_color=C["btn"], hover_color=C["btn_hover"],
                         corner_radius=4, width=40, height=26,
                         command=lambda: self.out_dir.set(filedialog.askdirectory() or self.out_dir.get())
                         ).pack(side=tk.LEFT, padx=(6, 0))
        else:
            tk.Entry(out_row, textvariable=self.out_dir, font=("Consolas", 10),
                     bg=C["input"], fg=C["text"]).pack(side=tk.LEFT, fill=tk.X, expand=True)
            tk.Button(out_row, text="浏览", font=("Microsoft YaHei UI", 9),
                      bg=C["btn"], fg=C["text2"],
                      command=lambda: self.out_dir.set(filedialog.askdirectory() or self.out_dir.get())
                      ).pack(side=tk.LEFT, padx=(6, 0))

        # ═══════════════════════════════════════
        #  码率模式（固定 / 源码率百分比）
        # ═══════════════════════════════════════
        tk.Frame(self.root, bg=C["border"], height=1).pack(fill=tk.X)

        # ═══════════════════════════════════════
        #  模式选择条（参考网页 .mode-tabs 设计）
        #  网页设计: 圆角标签，active状态高亮
        # ═══════════════════════════════════════
        mode_bar = tk.Frame(self.root, bg=C["bg1"], padx=12, pady=4)
        mode_bar.pack(fill=tk.X)
        self.mode_var = tk.StringVar(value="套框")
        self._mode_btns = {}
        modes = [("套框", "套框"), ("画中画", "画中画"),
                 ("横转竖", "横转竖"), ("超分", "超分"),
                 ("分割", "分割"), ("合并", "合并"), ("片头片尾", "片头片尾"),
                 ("帧修复", "帧修复"), ("流水线", "流水线")]
        mode_bar.columnconfigure(list(range(len(modes))), weight=1)
        for i, (txt, val) in enumerate(modes):
            if HAS_CTK:
                b = ctk.CTkButton(mode_bar, text=txt,
                                 font=("Microsoft YaHei UI", 11),
                                 fg_color=C["btn"], hover_color=C["btn_hover"],
                                 text_color=C["text2"], corner_radius=6,
                                 height=26,
                                 command=lambda v=val: self._on_mode_click(v))
                self._mode_btns[val] = b
            else:
                b = tk.Radiobutton(mode_bar, text=txt, variable=self.mode_var, value=val,
                                   font=("Microsoft YaHei UI", 11), bg=C["btn"], fg=C["text2"],
                                   activebackground=C["primary"], activeforeground="white",
                                   selectcolor=C["primary"], indicatoron=0,
                                   padx=16, pady=8, relief="flat", borderwidth=0,
                                   command=self._switch_mode)
            b.grid(row=0, column=i, sticky="ew", padx=(0, 6))
        if HAS_CTK:
            self._update_mode_btn_style()

        # ═══ 左右分栏 ═══
        panes = tk.Frame(self.root, bg=C["bg"])
        panes.pack(fill=tk.BOTH, expand=True, padx=6, pady=4)
        panes.columnconfigure(0, weight=3)
        panes.columnconfigure(1, weight=2)
        panes.rowconfigure(0, weight=1)

        # ── 左栏：模式内容区（可滚动） + 视频列表（固定底部）──
        left = tk.Frame(panes, bg=C["bg"])
        left.grid(row=0, column=0, sticky="nsew", padx=(0, 3))
        left.rowconfigure(0, weight=1)  # 模式内容区可伸缩
        left.rowconfigure(1, weight=0)  # 视频列表固定
        left.columnconfigure(0, weight=1)

        # 模式内容区 — 用Canvas+Scrollbar实现滚动
        mode_outer = tk.Frame(left, bg=C["bg"])
        mode_outer.grid(row=0, column=0, sticky="nsew")
        mode_canvas = tk.Canvas(mode_outer, bg=C["bg"], highlightthickness=0)
        mode_scrollbar = tk.Scrollbar(mode_outer, orient=tk.VERTICAL, command=mode_canvas.yview)
        self.content = tk.Frame(mode_canvas, bg=C["bg"])
        self.content.bind("<Configure>", lambda e: mode_canvas.configure(scrollregion=mode_canvas.bbox("all")))
        mode_canvas.create_window((0, 0), window=self.content, anchor="nw")
        mode_canvas.configure(yscrollcommand=mode_scrollbar.set)
        mode_canvas.pack(side=tk.LEFT, fill=tk.BOTH, expand=True)
        mode_scrollbar.pack(side=tk.RIGHT, fill=tk.Y)
        # 左栏滚轮：进入时绑定，离开时解绑
        def _bind_left_scroll(e):
            mode_canvas.bind_all("<MouseWheel>", lambda ev: mode_canvas.yview_scroll(int(-1 * (ev.delta / 120)), "units"))
        def _unbind_left_scroll(e):
            mode_canvas.unbind_all("<MouseWheel>")
        mode_canvas.bind("<Enter>", _bind_left_scroll)
        mode_canvas.bind("<Leave>", _unbind_left_scroll)

        # 统一视频列表（固定底部，只创建一次）
        video_list_frame = tk.Frame(left, bg=C["bg"])
        video_list_frame.grid(row=1, column=0, sticky="ew", pady=(4, 0))
        self._build_video_list(video_list_frame)

        # ── 右栏：设置 + 控制 ──
        right = tk.Frame(panes, bg=C["bg"])
        right.grid(row=0, column=1, sticky="nsew", padx=(3, 0))

        # 右栏用Canvas+Scrollbar实现滚动（小屏幕也能用）
        right_canvas = tk.Canvas(right, bg=C["bg"], highlightthickness=0)
        right_scrollbar = tk.Scrollbar(right, orient=tk.VERTICAL, command=right_canvas.yview)
        self.right_inner = tk.Frame(right_canvas, bg=C["bg"])
        self.right_inner.bind("<Configure>", lambda e: right_canvas.configure(scrollregion=right_canvas.bbox("all")))
        right_canvas.create_window((0, 0), window=self.right_inner, anchor="nw")
        right_canvas.configure(yscrollcommand=right_scrollbar.set)
        right_canvas.pack(side=tk.LEFT, fill=tk.BOTH, expand=True)
        right_scrollbar.pack(side=tk.RIGHT, fill=tk.Y)
        # 鼠标滚轮支持（仅在右栏Canvas上生效，不全局绑定）
        def _on_right_mousewheel(event):
            right_canvas.yview_scroll(int(-1 * (event.delta / 120)), "units")
        right_canvas.bind("<MouseWheel>", _on_right_mousewheel)
        # 鼠标进入右栏时绑定滚轮，离开时解绑，避免干扰其他区域
        def _bind_scroll(e):
            right_canvas.bind_all("<MouseWheel>", _on_right_mousewheel)
        def _unbind_scroll(e):
            right_canvas.unbind_all("<MouseWheel>")
        right_canvas.bind("<Enter>", _bind_scroll)
        right_canvas.bind("<Leave>", _unbind_scroll)

        ri = self.right_inner  # 简写

        # 编码设置
        ef = self._card(ri)
        if HAS_CTK:
            ctk.CTkLabel(ef, text="编码设置", font=("Microsoft YaHei UI", 10, "bold"),
                         text_color=C["text"]).pack(anchor="w")
        else:
            tk.Label(ef, text="⚙️ 编码设置", font=("Microsoft YaHei UI", 10, "bold"),
                     bg=C["card"], fg=C["text"]).pack(anchor="w")

        erow = tk.Frame(ef, bg=C["card"])
        erow.pack(fill=tk.X, pady=(2, 0))
        if HAS_CTK:
            ctk.CTkLabel(erow, text="编码:", font=("Microsoft YaHei UI", 9), text_color=C["text"]).pack(side=tk.LEFT)
        else:
            tk.Label(erow, text="编码:", font=("Microsoft YaHei UI", 9), bg=C["card"], fg=C["text"]).pack(side=tk.LEFT)
        self.codec_var = tk.StringVar(value="hevc_nvenc" if self.gpu else "libx265")
        codec_cb = ttk.Combobox(erow, textvariable=self.codec_var, values=["hevc_nvenc", "h264_nvenc", "libx265", "libx264"],
                     state="readonly", width=12)
        codec_cb.pack(side=tk.LEFT, padx=4)
        if HAS_CTK:
            ctk.CTkLabel(erow, text="码率:", font=("Microsoft YaHei UI", 9), text_color=C["text"]).pack(side=tk.LEFT, padx=(8, 0))
        else:
            tk.Label(erow, text="码率:", font=("Microsoft YaHei UI", 9), bg=C["card"], fg=C["text"]).pack(side=tk.LEFT, padx=(8, 0))
        self.bitrate_var = tk.StringVar(value="8000")
        if HAS_CTK:
            self.bitrate_entry_fixed = ctk.CTkEntry(erow, textvariable=self.bitrate_var, font=("Microsoft YaHei UI", 9),
                         width=50, fg_color=C["input"], text_color=C["text"],
                         border_color=C["border"], corner_radius=4, height=24)
            self.bitrate_entry_fixed.pack(side=tk.LEFT, padx=4)
            ctk.CTkLabel(erow, text="kbps", font=("Microsoft YaHei UI", 9), text_color=C["text2"]).pack(side=tk.LEFT)
        else:
            self.bitrate_entry_fixed = tk.Entry(erow, textvariable=self.bitrate_var, font=("Microsoft YaHei UI", 9),
                     width=6, bg=C["input"], fg=C["text"], insertbackground=C["text"],
                     relief="flat")
            self.bitrate_entry_fixed.pack(side=tk.LEFT, padx=4)
            tk.Label(erow, text="kbps", font=("Microsoft YaHei UI", 9), bg=C["card"], fg=C["text2"]).pack(side=tk.LEFT)
        # 码率模式切换
        if HAS_CTK:
            ctk.CTkRadioButton(erow, text="固定码率", variable=self.bitrate_mode, value="fixed",
                               font=("Microsoft YaHei UI", 9), text_color=C["text1"],
                               command=self._on_bitrate_mode_change).pack(side=tk.LEFT, padx=(4, 0))
            ctk.CTkRadioButton(erow, text="源码率", variable=self.bitrate_mode, value="percent",
                               font=("Microsoft YaHei UI", 9), text_color=C["text1"],
                               command=self._on_bitrate_mode_change).pack(side=tk.LEFT, padx=(4, 0))
        else:
            tk.Radiobutton(erow, text="固定码率", variable=self.bitrate_mode, value="fixed",
                           font=("Microsoft YaHei UI", 9), bg=C["card"], fg=C["text1"],
                           selectcolor=C["card"], activebackground=C["card"],
                           command=self._on_bitrate_mode_change).pack(side=tk.LEFT, padx=(4, 0))
            tk.Radiobutton(erow, text="源码率", variable=self.bitrate_mode, value="percent",
                           font=("Microsoft YaHei UI", 9), bg=C["card"], fg=C["text1"],
                           selectcolor=C["card"], activebackground=C["card"],
                           command=self._on_bitrate_mode_change).pack(side=tk.LEFT, padx=(4, 0))
        self.bitrate_entry_pct = tk.Entry(erow, textvariable=self.bitrate_percent,
                                          font=("Consolas", 9), width=6,
                                          bg=C["input"], fg=C["text"], state="disabled")
        self.bitrate_entry_pct.pack(side=tk.LEFT, padx=2)
        tk.Label(erow, text="%", font=("Consolas", 9), bg=C["card"], fg=C["text3"]).pack(side=tk.LEFT)


        # 编码预设
        if HAS_CTK:
            ctk.CTkLabel(erow, text="预设:", font=("Microsoft YaHei UI", 9), text_color=C["text"]).pack(side=tk.LEFT, padx=(8, 0))
        else:
            tk.Label(erow, text="预设:", font=("Microsoft YaHei UI", 9), bg=C["card"], fg=C["text"]).pack(side=tk.LEFT, padx=(8, 0))
        self.preset_var = tk.StringVar(value="自定义")
        self._presets = {
            "自定义": {},
            "🎬 高质量 (慢)": {"codec": "hevc_nvenc", "bitrate": "12000"},
            "⚡ 快速 (中)": {"codec": "hevc_nvenc", "bitrate": "6000"},
            "📦 小文件 (低)": {"codec": "libx265", "bitrate": "3000"},
            "🎯 B站推荐": {"codec": "hevc_nvenc", "bitrate": "4500"},
            "🖥️ 软件H265": {"codec": "libx265", "bitrate": "6000"},
            "🖥️ 软件H264": {"codec": "libx264", "bitrate": "8000"},
        }
        preset_cb = ttk.Combobox(erow, textvariable=self.preset_var,
                     values=list(self._presets.keys()),
                     state="readonly", width=14)
        preset_cb.pack(side=tk.LEFT, padx=4)
        preset_cb.bind("<<ComboboxSelected>>", self._apply_preset)

        # 合并选项
        erow2 = tk.Frame(ef, bg=C["card"])
        erow2.pack(fill=tk.X, pady=(4, 0))
        self.merge_var = tk.BooleanVar(value=False)
        self.segment_var = tk.BooleanVar(value=False)
        self.segment_minutes_var = tk.IntVar(value=90)
        self.batch_output_var = tk.BooleanVar(value=False)
        self.batch_episodes_var = tk.IntVar(value=12)
        if HAS_CTK:
            ctk.CTkCheckBox(erow2, text="合并", variable=self.merge_var,
                           font=("Microsoft YaHei UI", 9),
                           fg_color=C["primary"], hover_color=C["btn_hover"],
                           text_color=C["text"], corner_radius=4,
                           command=self._toggle_merge).pack(side=tk.LEFT)
        else:
            tk.Checkbutton(erow2, text="合并", variable=self.merge_var,
                           font=("Microsoft YaHei UI", 9), bg=C["card"], fg=C["text"],
                           selectcolor=C["primary"], activebackground=C["card"],
                           command=self._toggle_merge).pack(side=tk.LEFT)
        self.merge_mode = tk.StringVar(value="count")
        tk.Radiobutton(erow2, text="按数量", variable=self.merge_mode, value="count",
                       font=("Microsoft YaHei UI", 8), bg=C["card"], fg=C["text"],
                       selectcolor=C["card"], activebackground=C["card"],
                       command=self._toggle_merge).pack(side=tk.LEFT, padx=(6, 0))
        self.merge_count = tk.IntVar(value=2)
        self.merge_count_spin = tk.Spinbox(erow2, from_=2, to=20, textvariable=self.merge_count, width=3,
                   font=("Microsoft YaHei UI", 9), bg=C["input"], fg=C["text"],
                   buttonbackground=C["btn"], insertbackground=C["text"],
                   state="disabled")
        self.merge_count_spin.pack(side=tk.LEFT, padx=2)
        if HAS_CTK:
            ctk.CTkLabel(erow2, text="个合1", font=("Microsoft YaHei UI", 8), text_color=C["text2"]).pack(side=tk.LEFT)
        else:
            tk.Label(erow2, text="个合1", font=("Microsoft YaHei UI", 8), bg=C["card"], fg=C["text2"]).pack(side=tk.LEFT)
        tk.Radiobutton(erow2, text="单个文件夹合并", variable=self.merge_mode, value="folder",
                       font=("Microsoft YaHei UI", 8), bg=C["card"], fg=C["text"],
                       selectcolor=C["card"], activebackground=C["card"],
                       command=self._toggle_merge).pack(side=tk.LEFT, padx=(8, 0))

        # 并行处理 + 游戏模式
        erow3 = tk.Frame(ef, bg=C["card"])
        erow3.pack(fill=tk.X, pady=(4, 0))
        self.parallel_var = tk.IntVar(value=1)
        if HAS_CTK:
            ctk.CTkLabel(erow3, text="并行:", font=("Microsoft YaHei UI", 9), text_color=C["text"]).pack(side=tk.LEFT)
        else:
            tk.Label(erow3, text="🚀 并行:", font=("Microsoft YaHei UI", 9), bg=C["card"], fg=C["text"]).pack(side=tk.LEFT)
        tk.Spinbox(erow3, from_=1, to=4, textvariable=self.parallel_var, width=2,
                   font=("Microsoft YaHei UI", 9), bg=C["input"], fg=C["text"],
                   buttonbackground=C["btn"], insertbackground=C["text"]).pack(side=tk.LEFT, padx=2)
        if HAS_CTK:
            ctk.CTkLabel(erow3, text="路", font=("Microsoft YaHei UI", 8), text_color=C["text2"]).pack(side=tk.LEFT)
            ctk.CTkLabel(erow3, text="(多文件同时处理)", font=("Microsoft YaHei UI", 8), text_color=C["text3"]).pack(side=tk.LEFT, padx=(2, 0))
        else:
            tk.Label(erow3, text="路", font=("Microsoft YaHei UI", 8), bg=C["card"], fg=C["text2"]).pack(side=tk.LEFT)
            tk.Label(erow3, text="(多文件同时处理)", font=("Microsoft YaHei UI", 8), bg=C["card"], fg=C["text3"]).pack(side=tk.LEFT, padx=(2, 0))

        # 音频设置
        af = self._card(ri)
        if HAS_CTK:
            ctk.CTkLabel(af, text="音频设置", font=("Microsoft YaHei UI", 10, "bold"),
                         text_color=C["text"]).pack(anchor="w")
        else:
            tk.Label(af, text="音频设置", font=("Microsoft YaHei UI", 10, "bold"),
                     bg=C["card"], fg=C["text"]).pack(anchor="w")

        arow = tk.Frame(af, bg=C["card"])
        arow.pack(fill=tk.X, pady=(2, 0))
        
        # 音频编码格式
        if HAS_CTK:
            ctk.CTkLabel(arow, text="编码:", font=("Microsoft YaHei UI", 9), text_color=C["text"]).pack(side=tk.LEFT)
        else:
            tk.Label(arow, text="编码:", font=("Microsoft YaHei UI", 9), bg=C["card"], fg=C["text"]).pack(side=tk.LEFT)
        self.audio_codec_var = tk.StringVar(value="flac")
        audio_codec_cb = ttk.Combobox(arow, textvariable=self.audio_codec_var, 
                     values=["copy", "pcm_s24le", "pcm_s16le", "flac", "aac", "mp3", "opus"],
                     state="readonly", width=10)
        audio_codec_cb.pack(side=tk.LEFT, padx=4)
        
        # 音频预设
        if HAS_CTK:
            ctk.CTkLabel(arow, text="预设:", font=("Microsoft YaHei UI", 9), text_color=C["text"]).pack(side=tk.LEFT, padx=(8, 0))
        else:
            tk.Label(arow, text="预设:", font=("Microsoft YaHei UI", 9), bg=C["card"], fg=C["text"]).pack(side=tk.LEFT, padx=(8, 0))
        self.audio_preset_var = tk.StringVar(value="自定义")
        self._audio_presets = {
            "自定义": {},
            "B站推荐 (FLAC/48k/24bit)": {"codec": "flac", "sr": "48000", "bd": "24", "br": "192", "cl": "5"},
            "高质量无损 (PCM24bit/96k)": {"codec": "pcm_s24le", "sr": "96000", "bd": "24", "br": "192"},
            "FLAC无损 (32bit容器)": {"codec": "flac", "sr": "48000", "bd": "24", "br": "192"},
            "Hi-Res (AAC 320k/48kHz)": {"codec": "aac", "sr": "48000", "bd": "24", "br": "320"},
            "小文件 (AAC 192k)": {"codec": "aac", "sr": "48000", "bd": "24", "br": "192"},
            "极小文件 (AAC 128k)": {"codec": "aac", "sr": "48000", "bd": "24", "br": "128"},
            "保持原始 (copy)": {"codec": "copy", "sr": "48000", "bd": "24", "br": "192"},
        }
        audio_preset_cb = ttk.Combobox(arow, textvariable=self.audio_preset_var,
                     values=list(self._audio_presets.keys()),
                     state="readonly", width=24)
        audio_preset_cb.pack(side=tk.LEFT, padx=4)
        audio_preset_cb.bind("<<ComboboxSelected>>", self._apply_audio_preset)
        
        # 采样率
        if HAS_CTK:
            ctk.CTkLabel(arow, text="采样率:", font=("Microsoft YaHei UI", 9), text_color=C["text"]).pack(side=tk.LEFT, padx=(8, 0))
        else:
            tk.Label(arow, text="采样率:", font=("Microsoft YaHei UI", 9), bg=C["card"], fg=C["text"]).pack(side=tk.LEFT, padx=(8, 0))
        self.audio_sample_rate_var = tk.StringVar(value="48000")
        audio_sr_cb = ttk.Combobox(arow, textvariable=self.audio_sample_rate_var,
                     values=["48000", "96000", "44100", "22050"],
                     state="readonly", width=8)
        audio_sr_cb.pack(side=tk.LEFT, padx=4)
        if HAS_CTK:
            ctk.CTkLabel(arow, text="Hz", font=("Microsoft YaHei UI", 8), text_color=C["text2"]).pack(side=tk.LEFT)
        else:
            tk.Label(arow, text="Hz", font=("Microsoft YaHei UI", 8), bg=C["card"], fg=C["text2"]).pack(side=tk.LEFT)
        
        # 位深度（仅对FLAC/PCM有效）
        arow2 = tk.Frame(af, bg=C["card"])
        arow2.pack(fill=tk.X, pady=(4, 0))
        if HAS_CTK:
            ctk.CTkLabel(arow2, text="位深:", font=("Microsoft YaHei UI", 9), text_color=C["text"]).pack(side=tk.LEFT)
        else:
            tk.Label(arow2, text="位深:", font=("Microsoft YaHei UI", 9), bg=C["card"], fg=C["text"]).pack(side=tk.LEFT)
        self.audio_bit_depth_var = tk.StringVar(value="24")
        audio_bd_cb = ttk.Combobox(arow2, textvariable=self.audio_bit_depth_var,
                     values=["24", "16", "32"],
                     state="readonly", width=5)
        audio_bd_cb.pack(side=tk.LEFT, padx=4)
        if HAS_CTK:
            ctk.CTkLabel(arow2, text="bit", font=("Microsoft YaHei UI", 8), text_color=C["text2"]).pack(side=tk.LEFT)
            ctk.CTkLabel(arow2, text="(FLAC/PCM有效)", font=("Microsoft YaHei UI", 8), text_color=C["text3"]).pack(side=tk.LEFT, padx=(4, 0))
        else:
            tk.Label(arow2, text="bit", font=("Microsoft YaHei UI", 8), bg=C["card"], fg=C["text2"]).pack(side=tk.LEFT)
            tk.Label(arow2, text="(FLAC/PCM有效)", font=("Microsoft YaHei UI", 8), bg=C["card"], fg=C["text3"]).pack(side=tk.LEFT, padx=(4, 0))

        # FLAC压缩等级
        if HAS_CTK:
            ctk.CTkLabel(arow2, text="压缩等级:", font=("Microsoft YaHei UI", 9), text_color=C["text"]).pack(side=tk.LEFT, padx=(12, 0))
        else:
            tk.Label(arow2, text="压缩等级:", font=("Microsoft YaHei UI", 9), bg=C["card"], fg=C["text"]).pack(side=tk.LEFT, padx=(12, 0))
        self.audio_flac_level_var = tk.StringVar(value="5")
        flac_level_cb = ttk.Combobox(arow2, textvariable=self.audio_flac_level_var,
                     values=["0(最快)", "1", "2", "3", "4", "5(平衡)", "6", "7", "8(最小)"],
                     state="readonly", width=10)
        flac_level_cb.pack(side=tk.LEFT, padx=4)
        
        # 音频码率（仅对AAC/MP3/OPUS有效）
        if HAS_CTK:
            ctk.CTkLabel(arow2, text="码率:", font=("Microsoft YaHei UI", 9), text_color=C["text"]).pack(side=tk.LEFT, padx=(12, 0))
        else:
            tk.Label(arow2, text="码率:", font=("Microsoft YaHei UI", 9), bg=C["card"], fg=C["text"]).pack(side=tk.LEFT, padx=(12, 0))
        self.audio_bitrate_var = tk.StringVar(value="192")
        audio_br_entry = tk.Entry(arow2, textvariable=self.audio_bitrate_var, font=("Microsoft YaHei UI", 9),
                     width=5, bg=C["input"], fg=C["text"], insertbackground=C["text"], relief="flat")
        audio_br_entry.pack(side=tk.LEFT, padx=4)
        if HAS_CTK:
            ctk.CTkLabel(arow2, text="kbps", font=("Microsoft YaHei UI", 8), text_color=C["text2"]).pack(side=tk.LEFT)
            ctk.CTkLabel(arow2, text="(AAC/MP3有效)", font=("Microsoft YaHei UI", 8), text_color=C["text3"]).pack(side=tk.LEFT, padx=(4, 0))
        else:
            tk.Label(arow2, text="kbps", font=("Microsoft YaHei UI", 8), bg=C["card"], fg=C["text2"]).pack(side=tk.LEFT)
            tk.Label(arow2, text="(AAC/MP3有效)", font=("Microsoft YaHei UI", 8), bg=C["card"], fg=C["text3"]).pack(side=tk.LEFT, padx=(4, 0))

        # 游戏模式 + 片头片尾
        erow4 = tk.Frame(ef, bg=C["card"])
        erow4.pack(fill=tk.X, pady=(4, 0))
        self.game_mode = tk.BooleanVar(value=False)
        if HAS_CTK:
            ctk.CTkCheckBox(erow4, text="游戏模式", variable=self.game_mode,
                           font=("Microsoft YaHei UI", 9),
                           fg_color=C["primary"], hover_color=C["btn_hover"],
                           text_color=C["text"], corner_radius=4).pack(side=tk.LEFT)
        else:
            tk.Checkbutton(erow4, text="🎮 游戏模式", variable=self.game_mode,
                           font=("Microsoft YaHei UI", 9), bg=C["card"], fg=C["text"],
                           selectcolor=C["primary"], activebackground=C["card"]).pack(side=tk.LEFT)
        if HAS_CTK:
            ctk.CTkLabel(erow4, text="片头:", font=("Microsoft YaHei UI", 9), text_color=C["text"]).pack(side=tk.LEFT, padx=(12, 0))
            self.intro_label = ctk.CTkLabel(erow4, text="无", font=("Microsoft YaHei UI", 8), text_color=C["text3"])
        else:
            tk.Label(erow4, text="片头:", font=("Microsoft YaHei UI", 9), bg=C["card"], fg=C["text"]).pack(side=tk.LEFT, padx=(12, 0))
            self.intro_label = tk.Label(erow4, text="无", font=("Microsoft YaHei UI", 8), bg=C["card"], fg=C["text3"])
        self.intro_label.pack(side=tk.LEFT, padx=2)
        self._btn(erow4, "选择", self._select_intro, "btn").pack(side=tk.LEFT, padx=1)
        self._btn(erow4, "x", lambda: self._clear_intro_outro("intro"), "btn").pack(side=tk.LEFT, padx=(0, 8))
        if HAS_CTK:
            ctk.CTkLabel(erow4, text="片尾:", font=("Microsoft YaHei UI", 9), text_color=C["text"]).pack(side=tk.LEFT)
            self.outro_label = ctk.CTkLabel(erow4, text="无", font=("Microsoft YaHei UI", 8), text_color=C["text3"])
        else:
            tk.Label(erow4, text="片尾:", font=("Microsoft YaHei UI", 9), bg=C["card"], fg=C["text"]).pack(side=tk.LEFT)
            self.outro_label = tk.Label(erow4, text="无", font=("Microsoft YaHei UI", 8), bg=C["card"], fg=C["text3"])
        self.outro_label.pack(side=tk.LEFT, padx=2)
        self._btn(erow4, "选择", self._select_outro, "btn").pack(side=tk.LEFT, padx=1)
        self._btn(erow4, "x", lambda: self._clear_intro_outro("outro"), "btn").pack(side=tk.LEFT)

        # 裁剪设置（删除开头/结尾）
        erow5 = tk.Frame(ef, bg=C["card"])
        erow5.pack(fill=tk.X, pady=(4, 0))
        if HAS_CTK:
            ctk.CTkLabel(erow5, text="裁剪:", font=("Microsoft YaHei UI", 9), text_color=C["text"]).pack(side=tk.LEFT)
        else:
            tk.Label(erow5, text="裁剪:", font=("Microsoft YaHei UI", 9), bg=C["card"], fg=C["text"]).pack(side=tk.LEFT)
        
        # 删除开头
        self.trim_start_var = tk.DoubleVar(value=0)
        if HAS_CTK:
            ctk.CTkLabel(erow5, text="删开头:", font=("Microsoft YaHei UI", 9), text_color=C["text"]).pack(side=tk.LEFT, padx=(8, 0))
            self.trim_start_entry = ctk.CTkEntry(erow5, textvariable=self.trim_start_var, font=("Microsoft YaHei UI", 9),
                         width=50, fg_color=C["input"], text_color=C["text"],
                         border_color=C["border"], corner_radius=4, height=24)
            self.trim_start_entry.pack(side=tk.LEFT, padx=4)
            ctk.CTkLabel(erow5, text="秒", font=("Microsoft YaHei UI", 8), text_color=C["text2"]).pack(side=tk.LEFT)
        else:
            tk.Label(erow5, text="删开头:", font=("Microsoft YaHei UI", 9), bg=C["card"], fg=C["text"]).pack(side=tk.LEFT, padx=(8, 0))
            self.trim_start_entry = tk.Entry(erow5, textvariable=self.trim_start_var, font=("Microsoft YaHei UI", 9),
                     width=6, bg=C["input"], fg=C["text"], insertbackground=C["text"], relief="flat")
            self.trim_start_entry.pack(side=tk.LEFT, padx=4)
            tk.Label(erow5, text="秒", font=("Microsoft YaHei UI", 8), bg=C["card"], fg=C["text2"]).pack(side=tk.LEFT)
        
        # 删除结尾
        self.trim_end_var = tk.DoubleVar(value=0)
        if HAS_CTK:
            ctk.CTkLabel(erow5, text="删结尾:", font=("Microsoft YaHei UI", 9), text_color=C["text"]).pack(side=tk.LEFT, padx=(12, 0))
            self.trim_end_entry = ctk.CTkEntry(erow5, textvariable=self.trim_end_var, font=("Microsoft YaHei UI", 9),
                         width=50, fg_color=C["input"], text_color=C["text"],
                         border_color=C["border"], corner_radius=4, height=24)
            self.trim_end_entry.pack(side=tk.LEFT, padx=4)
            ctk.CTkLabel(erow5, text="秒", font=("Microsoft YaHei UI", 8), text_color=C["text2"]).pack(side=tk.LEFT)
        else:
            tk.Label(erow5, text="删结尾:", font=("Microsoft YaHei UI", 9), bg=C["card"], fg=C["text"]).pack(side=tk.LEFT, padx=(12, 0))
            self.trim_end_entry = tk.Entry(erow5, textvariable=self.trim_end_var, font=("Microsoft YaHei UI", 9),
                     width=6, bg=C["input"], fg=C["text"], insertbackground=C["text"], relief="flat")
            self.trim_end_entry.pack(side=tk.LEFT, padx=4)
            tk.Label(erow5, text="秒", font=("Microsoft YaHei UI", 8), bg=C["card"], fg=C["text2"]).pack(side=tk.LEFT)

        # 超分辨率设置（独立卡片）
        sf = self._card(ri)
        if HAS_CTK:
            ctk.CTkLabel(sf, text="超分辨率", font=("Microsoft YaHei UI", 10, "bold"),
                         text_color=C["text"]).pack(anchor="w")
        else:
            tk.Label(sf, text="超分辨率", font=("Microsoft YaHei UI", 10, "bold"),
                     bg=C["card"], fg=C["text"]).pack(anchor="w")

        srow = tk.Frame(sf, bg=C["card"])
        srow.pack(fill=tk.X, pady=(2, 0))
        
        # 工具选择
        if HAS_CTK:
            ctk.CTkLabel(srow, text="工具:", font=("Microsoft YaHei UI", 9), text_color=C["text"]).pack(side=tk.LEFT)
        else:
            tk.Label(srow, text="工具:", font=("Microsoft YaHei UI", 9), bg=C["card"], fg=C["text"]).pack(side=tk.LEFT)
        self.sr_tool_var = tk.StringVar(value="animejanai")
        if HAS_CTK:
            ctk.CTkRadioButton(srow, text="AnimeJaNai", variable=self.sr_tool_var, value="animejanai",
                               font=("Microsoft YaHei UI", 9), text_color=C["text"]).pack(side=tk.LEFT, padx=(8, 0))
            ctk.CTkRadioButton(srow, text="Video2X快", variable=self.sr_tool_var, value="video2x_fast",
                               font=("Microsoft YaHei UI", 9), text_color=C["text"]).pack(side=tk.LEFT, padx=(8, 0))
        else:
            tk.Radiobutton(srow, text="AnimeJaNai", variable=self.sr_tool_var, value="animejanai",
                          font=("Microsoft YaHei UI", 9), bg=C["card"], fg=C["text"]).pack(side=tk.LEFT, padx=(8, 0))
            tk.Radiobutton(srow, text="Video2X快", variable=self.sr_tool_var, value="video2x_fast",
                          font=("Microsoft YaHei UI", 9), bg=C["card"], fg=C["text"]).pack(side=tk.LEFT, padx=(8, 0))
        
        srow2 = tk.Frame(sf, bg=C["card"])
        srow2.pack(fill=tk.X, pady=(4, 0))
        
        # 放大倍数
        if HAS_CTK:
            ctk.CTkLabel(srow2, text="倍率:", font=("Microsoft YaHei UI", 9), text_color=C["text"]).pack(side=tk.LEFT)
        else:
            tk.Label(srow2, text="倍率:", font=("Microsoft YaHei UI", 9), bg=C["card"], fg=C["text"]).pack(side=tk.LEFT)
        self.sr_scale_var = tk.IntVar(value=4)
        if HAS_CTK:
            ctk.CTkRadioButton(srow2, text="2x (1080p→4K)", variable=self.sr_scale_var, value=2,
                               font=("Microsoft YaHei UI", 9), text_color=C["text"]).pack(side=tk.LEFT, padx=4)
            ctk.CTkRadioButton(srow2, text="4x (720p→4K)", variable=self.sr_scale_var, value=4,
                               font=("Microsoft YaHei UI", 9), text_color=C["text"]).pack(side=tk.LEFT, padx=4)
        else:
            tk.Radiobutton(srow2, text="2x (1080p→4K)", variable=self.sr_scale_var, value=2,
                          font=("Microsoft YaHei UI", 9), bg=C["card"], fg=C["text"]).pack(side=tk.LEFT, padx=4)
            tk.Radiobutton(srow2, text="4x (720p→4K)", variable=self.sr_scale_var, value=4,
                          font=("Microsoft YaHei UI", 9), bg=C["card"], fg=C["text"]).pack(side=tk.LEFT, padx=4)

        # 插帧选项（放在倍率同一行）
        self.enable_interp_var = tk.BooleanVar(value=False)
        if HAS_CTK:
            ctk.CTkCheckBox(srow2, text="插帧", variable=self.enable_interp_var,
                           font=("Microsoft YaHei UI", 9), text_color=C["text"],
                           fg_color=C["primary"], hover_color=C["primary_dark"],
                           corner_radius=4, border_width=2).pack(side=tk.LEFT, padx=(16, 0))
        else:
            tk.Checkbutton(srow2, text="插帧", variable=self.enable_interp_var,
                          font=("Microsoft YaHei UI", 9), bg=C["card"], fg=C["text"],
                          selectcolor=C["card"], activebackground=C["card"]).pack(side=tk.LEFT, padx=(16, 0))

        if HAS_CTK:
            ctk.CTkLabel(srow2, text="目标帧率:", font=("Microsoft YaHei UI", 9),
                        text_color=C["text"]).pack(side=tk.LEFT, padx=(8, 0))
        else:
            tk.Label(srow2, text="目标帧率:", font=("Microsoft YaHei UI", 9),
                    bg=C["card"], fg=C["text"]).pack(side=tk.LEFT, padx=(8, 0))

        self.interp_fps_var = tk.StringVar(value="60")
        if HAS_CTK:
            fps_combo = ctk.CTkComboBox(srow2, variable=self.interp_fps_var,
                                       values=["30", "60", "120", "144"],
                                       font=("Microsoft YaHei UI", 9), width=60,
                                       fg_color=C["input"], text_color=C["text"],
                                       border_color=C["border"], dropdown_fg_color=C["dropdown"],
                                       dropdown_hover_color=C["primary_light"],
                                       corner_radius=4, state="readonly")
            fps_combo.pack(side=tk.LEFT, padx=4)
            ctk.CTkLabel(srow2, text="fps", font=("Microsoft YaHei UI", 9),
                        text_color=C["text2"]).pack(side=tk.LEFT)
        else:
            fps_combo = ttk.Combobox(srow2, variable=self.interp_fps_var,
                                    values=["30", "60", "120", "144"],
                                    font=("Microsoft YaHei UI", 9), width=4, state="readonly")
            fps_combo.pack(side=tk.LEFT, padx=4)
            tk.Label(srow2, text="fps", font=("Microsoft YaHei UI", 9),
                    bg=C["card"], fg=C["text2"]).pack(side=tk.LEFT)


        # 码率设置
        srow3 = tk.Frame(sf, bg=C["card"])
        srow3.pack(fill=tk.X, pady=(4, 0))
        if HAS_CTK:
            ctk.CTkLabel(srow3, text="码率:", font=("Microsoft YaHei UI", 9), text_color=C["text"]).pack(side=tk.LEFT)
        else:
            tk.Label(srow3, text="码率:", font=("Microsoft YaHei UI", 9), bg=C["card"], fg=C["text"]).pack(side=tk.LEFT)
        self.sr_bitrate_var = tk.StringVar(value="8000")
        if HAS_CTK:
            ctk.CTkEntry(srow3, textvariable=self.sr_bitrate_var, width=70,
                        font=("Microsoft YaHei UI", 9), fg_color=C["input"], text_color=C["text"],
                        border_color=C["border"], corner_radius=4).pack(side=tk.LEFT, padx=4)
        else:
            tk.Entry(srow3, textvariable=self.sr_bitrate_var, width=8,
                    font=("Microsoft YaHei UI", 9), bg=C["input"], fg=C["text"]).pack(side=tk.LEFT, padx=4)
        if HAS_CTK:
            ctk.CTkLabel(srow3, text="kbps", font=("Microsoft YaHei UI", 9), text_color=C["text2"]).pack(side=tk.LEFT)
        else:
            tk.Label(srow3, text="kbps", font=("Microsoft YaHei UI", 9), bg=C["card"], fg=C["text2"]).pack(side=tk.LEFT)

        # 推荐码率按钮
        for br, label in [("4000", "4M"), ("8000", "8M"), ("12000", "12M"), ("20000", "20M")]:
            if HAS_CTK:
                ctk.CTkButton(srow3, text=label, width=36, height=22,
                             font=("Microsoft YaHei UI", 8), text_color=C["text"],
                             fg_color=C["card"], hover_color=C["hover"],
                             border_width=1, border_color=C["border"], corner_radius=4,
                             command=lambda v=br: self.sr_bitrate_var.set(v)).pack(side=tk.LEFT, padx=2)
            else:
                tk.Button(srow3, text=label, width=4, font=("Microsoft YaHei UI", 8),
                         bg=C["card"], fg=C["text"], command=lambda v=br: self.sr_bitrate_var.set(v)).pack(side=tk.LEFT, padx=2)

        # 工具对比
        cmp = self._card(sf)
        if HAS_CTK:
            ctk.CTkLabel(cmp, text="工具对比", font=("Microsoft YaHei UI", 9, "bold"),
                        text_color=C["text"]).pack(anchor="w")
        else:
            tk.Label(cmp, text="工具对比", font=("Microsoft YaHei UI", 9, "bold"),
                    bg=C["card"], fg=C["text"]).pack(anchor="w")

        tools_info = [
            ("AnimeJaNai", "TensorRT推理网络, 画质最佳, 速度~100FPS (推荐)"),

            ("Video2X快", "Video2X引擎+libplacebo, 23FPS 2x / 6FPS 4x"),
        ]
        for name, desc in tools_info:
            if HAS_CTK:
                ctk.CTkLabel(cmp, text=f"• {name}: {desc}", font=("Microsoft YaHei UI", 8),
                            text_color=C["text2"]).pack(anchor="w", padx=(8, 0))
            else:
                tk.Label(cmp, text=f"• {name}: {desc}", font=("Microsoft YaHei UI", 8),
                        bg=C["card"], fg=C["text2"]).pack(anchor="w", padx=(8, 0))

        # 开始/停止按钮（参考网页 .btn-success 设计）
        bf = self._card(ri, pady=12)
        btn_row = tk.Frame(bf, bg=C["card"])
        btn_row.pack(fill=tk.X)
        if HAS_CTK:
            self.btn_start = ctk.CTkButton(btn_row, text="开始处理",
                                          font=("Microsoft YaHei UI", 13, "bold"),
                                          fg_color=C["success"], hover_color=C["success_dark"],
                                          text_color="#111111", corner_radius=8,
                                          width=120, height=40, command=self._on_start_click)
            self.btn_start.pack(side=tk.LEFT)
            self.btn_stop = ctk.CTkButton(btn_row, text="停止",
                                         font=("Microsoft YaHei UI", 12),
                                         fg_color=C["danger"], hover_color=C["danger_dark"],
                                         text_color="white", corner_radius=8,
                                         width=70, height=40,
                                         command=self._on_stop_click, state="disabled")
            self.btn_stop.pack(side=tk.LEFT, padx=(10, 0))
        else:
            self.btn_start = tk.Button(btn_row, text="开始处理",
                                       font=("Microsoft YaHei UI", 12, "bold"),
                                       bg=C["success"], fg="#111111", relief="flat",
                                       activebackground=C["success_dark"],
                                       padx=20, pady=10, cursor="hand2", command=self._start)
            self.btn_start.pack(side=tk.LEFT)
            self.btn_stop = tk.Button(btn_row, text="停止", font=("Microsoft YaHei UI", 11),
                                      bg=C["danger"], fg="white", relief="flat",
                                      activebackground=C["danger_dark"],
                                      padx=12, pady=10, cursor="hand2", command=self._stop,
                                      state="disabled")
            self.btn_stop.pack(side=tk.LEFT, padx=(10, 0))

        # 总进度条（参考网页 .progress-bar 设计）
        pf = tk.Frame(bf, bg=C["card"])
        pf.pack(fill=tk.X, pady=(10, 0))
        self.progress = ttk.Progressbar(pf, mode="determinate", maximum=100,
                                        style="Dark.Horizontal.TProgressbar")
        self.progress.pack(side=tk.LEFT, fill=tk.X, expand=True)
        if HAS_CTK:
            self.lbl_eta = ctk.CTkLabel(pf, text="", font=("Consolas", 10, "bold"),
                                        text_color=C["primary"], padx=6)
        else:
            self.lbl_eta = tk.Label(pf, text="", font=("Consolas", 10, "bold"),
                                    bg=C["card"], fg=C["primary"], padx=6)
        self.lbl_eta.pack(side=tk.LEFT)

        # 多路并行状态面板（动态创建/销毁）
        self.worker_panel = tk.Frame(bf, bg=C["card"])
        self.worker_panel.pack(fill=tk.X, pady=(4, 0))
        self._worker_widgets = {}

        # 状态指示器
        if HAS_CTK:
            self.lbl_status = ctk.CTkLabel(ri, text="就绪 - 选择文件后点击开始",
                                           font=("Microsoft YaHei UI", 10),
                                           fg_color=C["primary_light"], text_color=C["primary"],
                                           corner_radius=6, padx=12, pady=8)
        else:
            self.lbl_status = tk.Label(ri, text="就绪 · 选择文件后点击开始",
                                       font=("Microsoft YaHei UI", 10), bg=C["primary_light"],
                                       fg=C["primary"], padx=12, pady=8)
        self.lbl_status.pack(fill=tk.X, pady=(0, 8))

        # 命令预览
        cpf = self._card(ri)
        if HAS_CTK:
            ctk.CTkLabel(cpf, text="命令预览", font=("Consolas", 10, "bold"),
                         text_color=C["text2"]).pack(anchor="w")
        else:
            tk.Label(cpf, text="命令预览", font=("Consolas", 10, "bold"),
                     bg=C["card"], fg=C["text2"]).pack(anchor="w")
        self.cmd_preview = tk.Text(cpf, height=3, font=("Consolas", 9), bg=C["code_bg"],
                                fg=C["code_fg"], relief="flat", wrap=tk.WORD,
                                insertbackground=C["text"], state=tk.DISABLED)
        self.cmd_preview.pack(fill=tk.X, pady=(6, 0))

        # 日志
        lf = self._card(ri, fill=tk.BOTH, expand=True, pady_pack=(0, 0))
        if HAS_CTK:
            ctk.CTkLabel(lf, text="处理日志", font=("Consolas", 10, "bold"),
                         text_color=C["text2"]).pack(anchor="w")
        else:
            tk.Label(lf, text="处理日志", font=("Consolas", 10, "bold"),
                     bg=C["card"], fg=C["text2"]).pack(anchor="w")
        self.log_text = tk.Text(lf, height=6, font=("Consolas", 9), bg=C["code_bg"],
                                fg=C["code_fg"], relief="flat", wrap=tk.WORD,
                                insertbackground=C["text"])
        self.log_text.pack(fill=tk.BOTH, expand=True, pady=(6, 0))

        # 绑定变量变化更新预览
        self.codec_var.trace_add("write", lambda *a: self._update_cmd_preview())
        self.bitrate_var.trace_add("write", lambda *a: self._update_cmd_preview())

        # ═══ 底部固定进度栏（始终可见）═══
        tk.Frame(self.root, bg=C["border"], height=1).pack(fill=tk.X)
        bottom_bar = tk.Frame(self.root, bg=C["bg2"], padx=12, pady=4)
        bottom_bar.pack(fill=tk.X, side=tk.BOTTOM)

        # 状态文字
        if HAS_CTK:
            self.bottom_status = ctk.CTkLabel(bottom_bar, text="就绪",
                                               font=("Microsoft YaHei UI", 10),
                                               text_color=C["text2"])
        else:
            self.bottom_status = tk.Label(bottom_bar, text="就绪",
                                           font=("Microsoft YaHei UI", 10),
                                           bg=C["bg2"], fg=C["text2"])
        self.bottom_status.pack(side=tk.LEFT)

        # 进度条
        self.bottom_progress = ttk.Progressbar(bottom_bar, mode="determinate",
                                                maximum=100, length=200,
                                                style="Dark.Horizontal.TProgressbar")
        self.bottom_progress.pack(side=tk.RIGHT, fill=tk.X, expand=True, padx=(10, 0))

        if HAS_CTK:
            self.bottom_eta = ctk.CTkLabel(bottom_bar, text="",
                                            font=("Consolas", 10, "bold"),
                                            text_color=C["primary"])
        else:
            self.bottom_eta = tk.Label(bottom_bar, text="",
                                        font=("Consolas", 10, "bold"),
                                        bg=C["bg2"], fg=C["primary"])
        self.bottom_eta.pack(side=tk.RIGHT)

        self._switch_mode()

    def _on_bitrate_mode_change(self):
        """切换码率模式时更新UI"""
        if self.bitrate_mode.get() == "percent":
            self.bitrate_entry_fixed.configure(state="disabled")
            self.bitrate_entry_pct.configure(state="normal")
        else:
            self.bitrate_entry_fixed.configure(state="normal")
            self.bitrate_entry_pct.configure(state="disabled")
        self._update_cmd_preview()

    # ═══════════════════════════════════════
    #  模式切换
    # ═══════════════════════════════════════
    def _on_mode_click(self, val):
        self.mode_var.set(val)
        self._update_mode_btn_style()
        self._switch_mode()

    def _update_mode_btn_style(self):
        cur = self.mode_var.get()
        for v, btn in self._mode_btns.items():
            if v == cur:
                btn.configure(fg_color=C["primary"], text_color="white")
            else:
                btn.configure(fg_color=C["btn"], text_color=C["text2"])

    def _switch_mode(self):
        for w in self.content.winfo_children():
            w.destroy()
        mode = self.mode_var.get()
        if mode == "套框":
            self._build_frame_page()
        elif mode == "画中画":
            self._build_pip_page()
        elif mode == "横转竖":
            self._build_rotate_page()
        elif mode == "超分":
            self._build_sr_page()
        elif mode == "分割":
            self._build_split_page()
        elif mode == "合并":
            self._build_merge_page()
        elif mode == "片头片尾":
            self._build_intro_outro_page()
        elif mode == "帧修复":
            self._build_fix_frame_page()
        elif mode == "流水线":
            self._build_pipeline_page()
        self._update_cmd_preview()

    # ═══════════════════════════════════════
    #  统一视频列表构建
    # ═══════════════════════════════════════
    def _build_video_list(self, parent, height=4):
        """统一的视频文件列表UI（参考网页 .card 设计）"""
        # 使用 _card 辅助方法创建带边框的卡片
        outer = tk.Frame(parent, bg=C["card_border"], padx=1, pady=1)
        vf = tk.Frame(outer, bg=C["card"], padx=12, pady=8)
        vf.pack(fill=tk.BOTH, expand=True)
        outer.pack(fill=tk.BOTH, expand=True, pady=(0, 8))

        # 标题栏
        title_row = tk.Frame(vf, bg=C["card"])
        title_row.pack(fill=tk.X, pady=(0, 10))
        tk.Label(title_row, text="视频文件", font=("Microsoft YaHei UI", 12, "bold"),
                 bg=C["card"], fg=C["text"]).pack(side=tk.LEFT)
        # 文件计数
        self.video_count_label = tk.Label(title_row, text="0 个文件",
                                          font=("Consolas", 10), bg=C["card"], fg=C["text3"])
        self.video_count_label.pack(side=tk.RIGHT)

        # 列表框 — 带边框
        list_border = tk.Frame(vf, bg=C["border"], padx=1, pady=1)
        list_border.pack(fill=tk.BOTH, expand=True, pady=(0, 10))
        vrow = tk.Frame(list_border, bg=C["input"])
        vrow.pack(fill=tk.BOTH, expand=True)
        self.video_listbox = tk.Listbox(vrow, height=height, font=("Consolas", 10),
                                        bg=C["input"], fg=C["text1"],
                                        selectbackground=C["primary"],
                                        selectforeground="white",
                                        highlightthickness=0,
                                        relief="flat",
                                        borderwidth=0)
        self.video_listbox.pack(side=tk.LEFT, fill=tk.BOTH, expand=True)
        sb = tk.Scrollbar(vrow, command=self.video_listbox.yview)
        sb.pack(side=tk.RIGHT, fill=tk.Y)
        self.video_listbox.configure(yscrollcommand=sb.set)

        # 操作按钮栏（参考网页 .btn 设计）
        bb = tk.Frame(vf, bg=C["card"])
        bb.pack(fill=tk.X)
        buttons = [
            ("添加视频", self._add_videos, C["primary"]),
            ("导入文件夹", self._import_folder, C["btn"]),
            ("文件夹合并", self._folder_merge, C["btn"]),
            ("批量合并", self._batch_folder_merge, C["btn"]),
            ("移除", self._remove_selected, C["btn"]),
            ("清空", self._clear_all, C["btn"]),
        ]
        for txt, cmd, bg in buttons:
            tk.Button(bb, text=txt, font=("Microsoft YaHei UI", 9),
                      bg=bg, fg=C["text1"] if bg == C["btn"] else "white",
                      activebackground=C["btn_hover"] if bg == C["btn"] else C["primary_dark"],
                      relief="flat", padx=10, pady=4, cursor="hand2",
                      command=cmd).pack(side=tk.LEFT, padx=(0, 6))

        # 恢复数据显示
        for f in self.videos:
            self.video_listbox.insert(tk.END, os.path.basename(f))
        for g in self.folder_groups:
            self.video_listbox.insert(tk.END, f"{g['name']} ({len(g['videos'])}个视频)")
        self._update_video_count()

        # 右键菜单
        self.context_menu = tk.Menu(self.video_listbox, tearoff=0,
                                     bg=C["card"], fg=C["text1"],
                                     activebackground=C["primary"],
                                     activeforeground="white",
                                     font=("Microsoft YaHei UI", 9))
        self.context_menu.add_command(label="🔧 时间戳错乱修复", command=self._fix_timestamp)
        self.context_menu.add_command(label="🎬 帧损坏修复(片头片尾)", command=self._fix_frame_corruption)
        self.context_menu.add_command(label="🔄 标记为未处理", command=self._toggle_processed)
        self.context_menu.add_separator()
        self.context_menu.add_command(label="📋 复制路径", command=self._copy_video_path)
        self.context_menu.add_command(label="📂 打开所在文件夹", command=self._open_containing_folder)
        self.video_listbox.bind("<Button-3>", self._show_context_menu)

        # 设置拖拽
        self._setup_listbox_dnd()

    def _update_video_count(self):
        """更新视频文件计数"""
        if hasattr(self, 'video_count_label'):
            count = len(self.videos) + len(self.folder_groups)
            self.video_count_label.configure(text=f"{count} 个文件")

    def _refresh_listbox(self):
        """刷新列表显示（文件夹名称模式）"""
        if not hasattr(self, 'video_listbox'):
            return
        self.video_listbox.delete(0, tk.END)
        # 显示文件夹组（文件夹名称 + 视频数量）
        for g in self.folder_groups:
            self.video_listbox.insert(tk.END, f"📁 {g['name']} ({len(g['videos'])}个视频)")
        # 显示单独添加的视频
        for v in self.videos:
            # 检查是否已经在文件夹组中
            in_group = any(v in g['videos'] for g in self.folder_groups)
            if not in_group:
                self.video_listbox.insert(tk.END, os.path.basename(v))
        self._update_video_count()

    def _setup_listbox_dnd(self):
        """为当前listbox设置拖拽"""
        if HAS_DND and hasattr(self, 'video_listbox'):
            try:
                self.video_listbox.drop_target_register(tkinterdnd2.DND_FILES)
                self.video_listbox.dnd_bind('<<Drop>>', self._on_listbox_drop)
            except Exception as e:
                self._log(f"⚠️ Listbox拖拽绑定失败: {e}")

    # ═══════════════════════════════════════
    #  统一文件管理
    # ═══════════════════════════════════════
    def _add_videos(self):
        files = filedialog.askopenfilenames(filetypes=[("视频", "*.mp4 *.mkv *.avi *.flv *.ts")])
        for f in files:
            if f not in self.videos:
                self.videos.append(f)
                self.video_listbox.insert(tk.END, os.path.basename(f))
        if files:
            self._save_config()
            self._update_source_info()

    def _update_source_info(self):
        """更新源信息显示"""
        if not hasattr(self, 'source_info_label'):
            return
        if self.videos:
            count = len(self.videos)
            total_size = sum(os.path.getsize(f) for f in self.videos if os.path.exists(f))
            size_mb = total_size / 1024 / 1024
            info = f"{count}个文件, {size_mb:.0f}MB"
            self._configure_label(self.source_info_label, text=info, fg=C["text"])
        elif self.folder_groups:
            total = sum(len(g["videos"]) for g in self.folder_groups)
            info = f"{len(self.folder_groups)}个文件夹, {total}个视频"
            self._configure_label(self.source_info_label, text=info, fg=C["text"])
        else:
            self._configure_label(self.source_info_label, text="未选择文件", fg=C["text3"])

    # ═══════════════════════════════════════
    #  右键菜单 + 已处理标记
    # ═══════════════════════════════════════
    def _show_context_menu(self, event):
        """显示右键菜单"""
        sel = self.video_listbox.nearest(event.y)
        if sel >= 0:
            self.video_listbox.selection_clear(0, tk.END)
            self.video_listbox.selection_set(sel)
            # 根据处理状态更新菜单文字
            if sel < len(self.videos):
                vpath = self.videos[sel]
                if vpath in self.processed_videos:
                    self.context_menu.entryconfigure(2, label="🔄 标记为未处理")
                else:
                    self.context_menu.entryconfigure(2, label="✅ 标记为已处理")
            self.context_menu.post(event.x_root, event.y_root)

    def _toggle_processed(self):
        """切换选中视频的处理状态"""
        sel = self.video_listbox.curselection()
        if not sel:
            return
        idx = sel[0]
        if idx >= len(self.videos):
            return
        vpath = self.videos[idx]
        if vpath in self.processed_videos:
            self.processed_videos.discard(vpath)
            self.video_listbox.itemconfigure(idx, fg=C["text1"])
            self._log(f"🔄 已取消处理标记: {os.path.basename(vpath)}")
        else:
            self.processed_videos.add(vpath)
            self.video_listbox.itemconfigure(idx, fg=C["text3"])
            self._log(f"✅ 已标记为已处理: {os.path.basename(vpath)}")
        self._save_config()

    def _mark_processed(self, video_path):
        """标记视频为已处理"""
        self.processed_videos.add(video_path)
        # 更新listbox显示
        if video_path in self.videos:
            idx = self.videos.index(video_path)
            if hasattr(self, 'video_listbox'):
                try:
                    self.video_listbox.itemconfigure(idx, fg=C["text3"])
                except:
                    pass
        self._save_config()

    def _copy_video_path(self):
        """复制选中视频路径到剪贴板"""
        sel = self.video_listbox.curselection()
        if not sel:
            return
        idx = sel[0]
        if idx < len(self.videos):
            self.root.clipboard_clear()
            self.root.clipboard_append(self.videos[idx])
            self._log(f"📋 已复制路径")

    def _open_containing_folder(self):
        """打开选中视频/文件夹所在的目录"""
        sel = self.video_listbox.curselection()
        if not sel:
            return
        idx = sel[0]
        if idx < len(self.videos):
            # 单个视频文件
            video_path = self.videos[idx]
            folder = os.path.dirname(video_path)
        elif self.folder_groups:
            # 文件夹组
            fg_idx = idx - len(self.videos)
            if 0 <= fg_idx < len(self.folder_groups):
                group = self.folder_groups[fg_idx]
                if group.get("videos"):
                    folder = os.path.dirname(group["videos"][0])
                else:
                    return
            else:
                return
        else:
            return

        if os.path.isdir(folder):
            try:
                os.startfile(folder)
                self._log(f"📂 已打开目录: {folder}")
            except Exception as e:
                self._log(f"❌ 打开目录失败: {e}")

    def _fix_timestamp(self):
        """修复选中视频的时间戳错乱问题"""
        sel = self.video_listbox.curselection()
        if not sel:
            return
        idx = sel[0]
        if idx >= len(self.videos):
            return
        vpath = self.videos[idx]
        if not os.path.exists(vpath):
            self._log(f"❌ 文件不存在: {os.path.basename(vpath)}")
            return
        self._log(f"🔧 修复时间戳: {os.path.basename(vpath)}")
        try:
            import tempfile
            temp_out = os.path.join(tempfile.gettempdir(), f"fix_ts_{os.path.basename(vpath)}.mp4")
            # 先尝试转封装（快速）
            cmd = [self.ffmpeg, '-y', '-fflags', '+discardcorrupt',
                   '-i', vpath,
                   '-c', 'copy',
                   '-avoid_negative_ts', 'make_zero',
                   '-video_track_timescale', '90000',
                   '-movflags', '+faststart', temp_out]
            r = subprocess.run(cmd, capture_output=True, timeout=300)
            if r.returncode == 0 and os.path.exists(temp_out):
                os.replace(temp_out, vpath)
                self._log(f"  ✅ 时间戳修复完成（转封装）")
            else:
                # 转封装失败，重编码
                self._log(f"  ⚠️ 转封装失败，尝试重编码...")
                vcodec, pix_fmt, fps, _tb = self._detect_video_codec(vpath)
                info = self._get_video_info(vpath)
                cmd2 = [self.ffmpeg, '-y', '-hwaccel', 'cuda', '-i', vpath,
                        '-c:v', vcodec, '-pix_fmt', pix_fmt,
                        '-vf', f'fps={fps}',
                        *self._get_audio_args(), '-avoid_negative_ts', 'make_zero',
                        '-video_track_timescale', '90000',
                        '-movflags', '+faststart', temp_out]
                r2 = subprocess.run(cmd2, capture_output=True, timeout=600)
                if r2.returncode == 0 and os.path.exists(temp_out):
                    os.replace(temp_out, vpath)
                    self._log(f"  ✅ 时间戳修复完成（重编码）")
                else:
                    self._log(f"  ❌ 修复失败")
                    try: os.remove(temp_out)
                    except: pass
        except Exception as e:
            self._log(f"  ❌ 修复异常: {e}")

    def _fix_frame_corruption(self):
        """修复片头片尾帧损坏（画面不显示）问题"""
        sel = self.video_listbox.curselection()
        if not sel:
            return
        idx = sel[0]
        if idx >= len(self.videos):
            return
        vpath = self.videos[idx]
        if not os.path.exists(vpath):
            self._log(f"❌ 文件不存在: {os.path.basename(vpath)}")
            return
        if not self.intro_video and not self.outro_video:
            self._log("❌ 未设置片头/片尾，无法修复")
            return

        self._log(f"🎬 帧损坏修复: {os.path.basename(vpath)}")
        threading.Thread(target=self._fix_frame_corruption_thread, args=(vpath,), daemon=True).start()

    def _fix_frame_corruption_thread(self, vpath):
        """帧损坏修复线程"""
        try:
            import tempfile

            # 1. 检测片头片尾时长
            intro_dur = 0
            outro_dur = 0
            if self.intro_video and os.path.exists(self.intro_video):
                intro_dur = self._get_video_info(self.intro_video).get("duration", 0)
                self._log(f"  📎 片头: {intro_dur:.1f}秒")
            if self.outro_video and os.path.exists(self.outro_video):
                outro_dur = self._get_video_info(self.outro_video).get("duration", 0)
                self._log(f"  📎 片尾: {outro_dur:.1f}秒")

            if intro_dur == 0 and outro_dur == 0:
                self._log("❌ 片头片尾时长为0，无法修复")
                return

            # 2. 检测当前视频参数
            main_info = self._get_video_info(vpath)
            total_dur = main_info.get("duration", 0)
            self._log(f"  📊 当前总时长: {total_dur/60:.1f}分钟")

            if total_dur <= intro_dur + outro_dur + 10:
                self._log("❌ 视频时长异常，无法确定裁剪点")
                return

            # 3. 裁剪掉片头片尾，得到原始正片
            main_start = intro_dur
            main_end = total_dur - outro_dur
            main_only_dur = main_end - main_start
            self._log(f"  ✂️ 裁剪正片: {main_start:.1f}s ~ {main_end:.1f}s ({main_only_dur/60:.1f}分钟)")

            temp_main = os.path.join(tempfile.gettempdir(), "fix_fc_main.mp4")
            cmd = [self.ffmpeg, '-y', '-ss', str(main_start), '-i', vpath,
                   '-t', str(main_only_dur),
                   '-c', 'copy', '-avoid_negative_ts', 'make_zero',
                   '-movflags', '+faststart', temp_main]
            r = subprocess.run(cmd, capture_output=True, timeout=600)
            if r.returncode != 0:
                self._log("❌ 正片裁剪失败")
                try: os.remove(temp_main)
                except: pass
                return

            # 4. 检测正片参数
            main_vcodec, main_pix_fmt, main_fps, main_tb = self._detect_video_codec(temp_main)
            main_tw = main_info.get("width", 1920)
            main_th = main_info.get("height", 1080)
            tb_num, tb_den = main_tb.split("/")
            self._log(f"  🔍 正片: {main_vcodec} {main_tw}x{main_th} {main_fps}fps TB={main_tb}")

            # 5. 重编码片头片尾匹配正片参数
            clean_parts = [temp_main]
            for label, src in [("片头", self.intro_video), ("片尾", self.outro_video)]:
                if not src or not os.path.exists(src):
                    continue
                cached = self._get_cached_intro_outro(src, main_vcodec, main_tw, main_th, main_fps, main_pix_fmt, main_tb)
                if cached:
                    self._log(f"  📦 使用缓存: {label}")
                    clean_parts.append(cached)
                    continue
                cache_p = self._get_intro_outro_cache_path(src, main_vcodec, main_tw, main_th, main_fps, main_pix_fmt, main_tb)
                remux_cmd = [self.ffmpeg, '-y', '-hwaccel', 'cuda',
                             '-i', src,
                             '-map', '0:v:0', '-map', '0:a:0',
                             '-vf', f'fps={main_fps},scale={main_tw}:{main_th}:force_original_aspect_ratio=decrease,pad={main_tw}:{main_th}:(ow-iw)/2:(oh-ih)/2,setsar=1',
                            '-c:v', main_vcodec, '-pix_fmt', main_pix_fmt,
                            '-video_track_timescale', tb_den,
                             *self._get_audio_args(), '-avoid_negative_ts', 'make_zero',
                            '-movflags', '+faststart', cache_p]
                self._log(f"  🔄 重编码{label} (匹配 TB={main_tb})")
                r = subprocess.run(remux_cmd, capture_output=True, timeout=600)
                if r.returncode == 0 and os.path.exists(cache_p):
                    clean_parts.append(cache_p)
                else:
                    self._log(f"  ⚠️ {label}重编码失败，使用原文件")
                    clean_parts.append(src)

            # 片尾放在最后（片头在前，正片在中，片尾在后）
            # clean_parts 当前顺序: [main, intro?, outro?]
            # 需要调整为: [intro?, main, outro?]
            ordered = []
            if self.intro_video and os.path.exists(self.intro_video):
                ordered.append(clean_parts[1] if len(clean_parts) > 1 else clean_parts[0])
            ordered.append(clean_parts[0])  # 正片
            if self.outro_video and os.path.exists(self.outro_video):
                idx_outro = 2 if (self.intro_video and os.path.exists(self.intro_video)) else 1
                if idx_outro < len(clean_parts):
                    ordered.append(clean_parts[idx_outro])

            # 6. concat demuxer 拼接
            list_file = os.path.join(tempfile.gettempdir(), "fix_fc_concat.txt")
            with open(list_file, 'w', encoding='utf-8') as f:
                for p in ordered:
                    f.write(f"file '{p.replace(chr(92), '/')}'\n")

            temp_out = vpath + ".fix_fc.mp4"
            cmd = [self.ffmpeg, '-y', '-fflags', '+discardcorrupt',
                   '-f', 'concat', '-safe', '0', '-i', list_file,
                   '-c', 'copy', '-avoid_negative_ts', 'make_zero',
                   '-max_muxing_queue_size', '2048',
                   '-movflags', '+faststart', temp_out]
            self._log(f"  🔗 拼接 {len(ordered)} 段...")
            proc = subprocess.Popen(cmd, stdout=subprocess.DEVNULL, stderr=subprocess.PIPE)
            _, stderr = proc.communicate(timeout=3600)

            if proc.returncode == 0 and os.path.exists(temp_out):
                final_dur = self._get_video_info(temp_out).get("duration", 0)
                self._log(f"  🎬 修复完成! 最终时长: {final_dur/60:.1f}分钟")
                # 替换原文件
                os.replace(temp_out, vpath)
                self._log(f"  ✅ 已替换原文件")
            else:
                err_msg = stderr.decode('utf-8', errors='replace')[-200:] if stderr else ''
                self._log(f"  ❌ 拼接失败: {err_msg}")
                try: os.remove(temp_out)
                except: pass

            # 清理
            try: os.remove(temp_main)
            except: pass
            try: os.remove(list_file)
            except: pass

        except Exception as e:
            self._log(f"  ❌ 帧损坏修复异常: {e}")

    def _import_folder(self):
        """导入文件夹：加载所有视频，支持追加"""
        d = filedialog.askdirectory()
        if not d:
            return
        videos = sorted([os.path.join(d, f) for f in os.listdir(d) if f.lower().endswith(VIDEO_EXTS)], key=_natural_sort_key)
        if not videos:
            messagebox.showwarning("提示", "文件夹内没有视频文件")
            return
        # 追加模式：不清空，直接添加
        folder_name = os.path.basename(d)
        self.folder_groups.append({"name": folder_name, "videos": videos})
        for v in videos:
            self.videos.append(v)
        self.folder_name = folder_name
        # 刷新列表显示（显示文件夹名称）
        self._refresh_listbox()
        self._log(f"📂 导入文件夹: {folder_name} ({len(videos)}个视频)")
        self._save_config()
        self._update_source_info()

    def _folder_merge(self):
        """文件夹合并：导入文件夹内所有视频，合并为1个（追加模式）"""
        d = filedialog.askdirectory()
        if not d:
            return
        videos = sorted([os.path.join(d, f) for f in os.listdir(d) if f.lower().endswith(VIDEO_EXTS)], key=_natural_sort_key)
        if not videos:
            messagebox.showwarning("提示", "文件夹内没有视频文件")
            return
        # 追加模式：不清空，直接添加
        folder_name = os.path.basename(d)
        self.folder_groups.append({"name": folder_name, "videos": videos})
        for v in videos:
            self.videos.append(v)
        self.folder_name = folder_name
        self.merge_var.set(True)
        self.merge_count.set(len(videos))
        self._toggle_merge()
        # 刷新列表显示（显示文件夹名称）
        self._refresh_listbox()
        self._log(f"📂 文件夹合并: {folder_name} ({len(videos)}个视频)")
        self._save_config()
        self._update_source_info()

    def _batch_folder_merge(self):
        """批量导入文件夹：逐个文件夹处理"""
        # 先选择父文件夹
        parent = filedialog.askdirectory(title="选择包含子文件夹的父目录")
        if not parent:
            return

        # 扫描子文件夹
        subfolders = []
        for item in sorted(os.listdir(parent)):
            item_path = os.path.join(parent, item)
            if os.path.isdir(item_path):
                videos = sorted([os.path.join(item_path, f) for f in os.listdir(item_path)
                                if f.lower().endswith(VIDEO_EXTS)], key=_natural_sort_key)
                if videos:
                    subfolders.append((item, videos))

        if subfolders:
            # 找到子文件夹，询问用户
            msg = f"找到 {len(subfolders)} 个包含视频的子文件夹：\n\n"
            for name, vids in subfolders[:10]:
                msg += f"  • {name} ({len(vids)}个视频)\n"
            if len(subfolders) > 10:
                msg += f"  ... 还有 {len(subfolders)-10} 个\n"
            msg += f"\n是否全部导入？"
            if messagebox.askyesno("批量合并", msg):
                # 追加模式：不清空，直接添加
                for name, videos in subfolders:
                    self.folder_groups.append({"name": name, "videos": videos})
                    self._log(f"📁 添加文件夹: {name} ({len(videos)}个视频)")
                self._log(f"📁 共添加{len(self.folder_groups)}个文件夹，处理时自动逐个合并")
                # 刷新列表显示（显示文件夹名称）
                self._refresh_listbox()
                self._save_config()
                return
        else:
            # 没有子文件夹，把父文件夹当作一个文件夹
            videos = sorted([os.path.join(parent, f) for f in os.listdir(parent)
                            if f.lower().endswith(VIDEO_EXTS)], key=_natural_sort_key)
            if not videos:
                messagebox.showwarning("提示", "文件夹内没有视频文件")
                return
            folder_name = os.path.basename(parent)
            self.folder_groups.append({"name": folder_name, "videos": videos})
            self.video_listbox.insert(tk.END, f"📁 {folder_name} ({len(videos)}个视频)")
            self._log(f"📁 添加文件夹: {folder_name} ({len(videos)}个视频)")
            self._save_config()

    def _remove_selected(self):
        sel = self.video_listbox.curselection()
        if not sel:
            return
        video_count = len(self.videos)
        for i in reversed(sel):
            self.video_listbox.delete(i)
            if i < video_count:
                self.videos.pop(i)
            else:
                gi = i - video_count
                if 0 <= gi < len(self.folder_groups):
                    self.folder_groups.pop(gi)
        self._save_config()
        self._update_video_count()
        self._update_source_info()

    def _clear_all(self):
        self.video_listbox.delete(0, tk.END)
        self.videos.clear()
        self.folder_groups.clear()
        self.folder_name = None
        self._save_config()

    # ═══════════════════════════════════════
    #  统一拖拽处理
    # ═══════════════════════════════════════
    def _init_drag_drop(self):
        if HAS_DND:
            try:
                self.root.drop_target_register(tkinterdnd2.DND_FILES)
                self.root.dnd_bind('<<Drop>>', self._on_drop)
            except Exception as e:
                print(f"⚠️ 拖拽初始化失败: {e}")

    def _on_drop(self, event):
        if event.data:
            files = self._parse_drop_data(event.data)
            self._process_dropped_items(files)

    def _on_listbox_drop(self, event):
        if event.data:
            files = self._parse_drop_data(event.data)
            self._process_dropped_items(files)

    def _parse_drop_data(self, data):
        files = []
        if isinstance(data, str):
            parts = re.findall(r'\{([^}]+)\}|([^\s]+)', data)
            for part in parts:
                path = part[0] if part[0] else part[1]
                if path:
                    files.append(path)
        return files

    def _process_dropped_items(self, items):
        if not items:
            return
        folders, video_files = [], []
        for item in items:
            if os.path.isdir(item):
                vids = [f for f in os.listdir(item) if f.lower().endswith(VIDEO_EXTS)]
                if vids:
                    folders.append(item)
                else:
                    self._log(f"⚠️ 文件夹内没有视频文件: {os.path.basename(item)}")
            elif os.path.isfile(item) and item.lower().endswith(VIDEO_EXTS):
                video_files.append(item)

        if folders:
            for folder in folders:
                folder_name = os.path.basename(folder)
                folder_videos = sorted([os.path.join(folder, f) for f in os.listdir(folder) if f.lower().endswith(VIDEO_EXTS)], key=_natural_sort_key)
                if not any(g['name'] == folder_name for g in self.folder_groups):
                    self.folder_groups.append({"name": folder_name, "videos": folder_videos})
                    if hasattr(self, 'video_listbox'):
                        self.video_listbox.insert(tk.END, f"📁 {folder_name} ({len(folder_videos)}个视频)")
                    self._log(f"📁 拖拽添加文件夹: {folder_name} ({len(folder_videos)}个视频)")
                else:
                    self._log(f"⚠️ 文件夹已存在: {folder_name}")
            self._save_config()

        if video_files:
            for video in video_files:
                if video not in self.videos:
                    self.videos.append(video)
                    if hasattr(self, 'video_listbox'):
                        self.video_listbox.insert(tk.END, os.path.basename(video))
            self._save_config()

        if folders or video_files:
            self._log(f"📊 当前: {len(self.folder_groups)}个文件夹, {len(self.videos)}个视频")

    # ═══════════════════════════════════════
    #  页面1: 视频套框
    # ═══════════════════════════════════════
    def _build_frame_page(self):
        card = self._card(self.content, padx=12, pady=10)

        ctk.CTkLabel(card, text="模板图片", font=("Microsoft YaHei UI", 12, "bold"),
                     text_color=C["text"]).pack(anchor="w") if HAS_CTK else tk.Label(card, text="模板图片", font=("Microsoft YaHei UI", 12, "bold"), bg=C["card"], fg=C["text"]).pack(anchor="w")
        ctk.CTkLabel(card, text="选择背景框模板，然后框选视频区域",
                     font=("Microsoft YaHei UI", 9), text_color=C["text3"]).pack(anchor="w", pady=(2, 8)) if HAS_CTK else tk.Label(card, text="选择背景框模板，然后框选视频区域", font=("Microsoft YaHei UI", 9), bg=C["card"], fg=C["text3"]).pack(anchor="w", pady=(2, 8))

        tr = tk.Frame(card, bg=C["card"])
        tr.pack(fill=tk.X)
        if HAS_CTK:
            self.frame_template_label = ctk.CTkLabel(tr, text="未选择模板", font=("Consolas", 10),
                                                     fg_color=C["input"], text_color=C["text3"],
                                                     corner_radius=4, anchor="w", padx=10, pady=8)
        else:
            self.frame_template_label = tk.Label(tr, text="未选择模板", font=("Consolas", 10),
                                                 bg=C["input"], fg=C["text3"], anchor="w", padx=10, pady=8)
        self.frame_template_label.pack(side=tk.LEFT, fill=tk.X, expand=True)
        self._btn(tr, "选择模板", self._frame_load_template, "primary").pack(side=tk.LEFT, padx=(8, 0))
        self._btn(tr, "框选区域", self._frame_select_roi, "warning").pack(side=tk.LEFT, padx=(8, 0))
        self._btn(tr, "保存", lambda: (self._save_config(), messagebox.showinfo("保存", "套框模板和区域设置已保存！")),
                  "success").pack(side=tk.LEFT, padx=(8, 0))
        self._btn(tr, "预览", self._frame_preview, "btn").pack(side=tk.LEFT, padx=(8, 0))
        if HAS_CTK:
            self.frame_roi_label = ctk.CTkLabel(card, text="", font=("Consolas", 10), text_color=C["text2"])
        else:
            self.frame_roi_label = tk.Label(card, text="", font=("Consolas", 10), bg=C["card"], fg=C["text2"])
        self.frame_roi_label.pack(anchor="w", pady=(6, 0))

        # 旋转设置（独立于框选器）
        rot_frame = tk.Frame(card, bg=C["card"])
        rot_frame.pack(fill=tk.X, pady=(8, 0))
        if HAS_CTK:
            ctk.CTkLabel(rot_frame, text="视频旋转", font=("Microsoft YaHei UI", 10, "bold"),
                        text_color=C["text"]).pack(side=tk.LEFT)
        else:
            tk.Label(rot_frame, text="视频旋转", font=("Microsoft YaHei UI", 10, "bold"),
                    bg=C["card"], fg=C["text"]).pack(side=tk.LEFT)
        self.frame_rot_var = tk.StringVar(value=str(getattr(self, 'frame_rotation', 0)))
        rot_options = [("不旋转", "0"), ("顺时针90°", "90"), ("逆时针90°", "-90"), ("180°", "180")]
        for text, val in rot_options:
            if HAS_CTK:
                ctk.CTkRadioButton(rot_frame, text=text, variable=self.frame_rot_var, value=val,
                                   font=("Microsoft YaHei UI", 9),
                                   fg_color=C["primary"], hover_color=C["btn_hover"],
                                   text_color=C["text2"]).pack(side=tk.LEFT, padx=(10, 0))
            else:
                tk.Radiobutton(rot_frame, text=text, variable=self.frame_rot_var, value=val,
                               font=("Microsoft YaHei UI", 9), bg=C["card"], fg=C["text2"],
                               selectcolor=C["card"], activebackground=C["card"]).pack(side=tk.LEFT, padx=(10, 0))
        # 同步到 frame_rotation
        def _sync_rot(*a):
            self.frame_rotation = int(self.frame_rot_var.get())
            self._save_config()
        self.frame_rot_var.trace_add("write", _sync_rot)

        # 恢复数据显示
        if self.frame_template:
            if HAS_CTK:
                self.frame_template_label.configure(text=os.path.basename(self.frame_template), text_color=C["text"])
            else:
                self._configure_label(self.frame_template_label, text=os.path.basename(self.frame_template), fg=C["text"])
        if self.frame_roi:
            x, y, w, h = self.frame_roi
            w, h = w // 2 * 2, h // 2 * 2
            rot = getattr(self, 'frame_rotation', 0)
            rot_txt = f" 旋转{rot}°" if rot else ""
            self.frame_roi_label.configure(text=f"已框选: x={x} y={y} w={w} h={h}{rot_txt}")

    def _frame_load_template(self):
        p = filedialog.askopenfilename(filetypes=[("媒体文件", "*.png *.jpg *.jpeg *.bmp *.mp4 *.mkv *.avi *.flv *.ts")])
        if p:
            self.frame_template = p
            ext = os.path.splitext(p)[1].lower()
            is_video = ext in VIDEO_EXTS
            label = f"{'🎬' if is_video else '🖼'} {os.path.basename(p)}"
            self._configure_label(self.frame_template_label, text=label, fg=C["text"])
            self._save_config()

    def _frame_select_roi(self):
        if not self.frame_template:
            messagebox.showwarning("提示", "请先选择模板图片"); return
        try:
            import cv2
            ext = os.path.splitext(self.frame_template)[1].lower()
            is_video = ext in VIDEO_EXTS

            if is_video:
                cap = cv2.VideoCapture(self.frame_template)
                ret, img = cap.read()
                cap.release()
                if not ret:
                    messagebox.showerror("错误", "无法读取视频模板第一帧"); return
            else:
                from PIL import Image, ExifTags
                pil_img = Image.open(self.frame_template)
                try:
                    exif = pil_img._getexif()
                    if exif:
                        for tag, val in exif.items():
                            if ExifTags.TAGS.get(tag) == 'Orientation':
                                if val == 3: pil_img = pil_img.rotate(180, expand=True)
                                elif val == 6: pil_img = pil_img.rotate(270, expand=True)
                                elif val == 8: pil_img = pil_img.rotate(90, expand=True)
                                break
                except: pass
                img = cv2.cvtColor(np.array(pil_img), cv2.COLOR_RGB2BGR)

            if img is None:
                messagebox.showerror("错误", "无法读取模板图片"); return
            vid_path = self.frame_template if is_video else (self.videos[0] if self.videos else None)
            # 默认不生成框，用户手动拉
            roi = self._custom_roi_select(img, "框选视频区域", init_roi=None, video_path=vid_path)
            print(f"[ROI] returned: {roi}")
            if roi and roi.get("roi"):
                new_rot = roi.get("rotation", 0)
                self.frame_roi = roi["roi"]
                self.frame_rotation = new_rot
                x, y, w2, h2 = roi["roi"]
                rot = new_rot
                rot_txt = f" 旋转{rot}°" if rot else ""
                self.frame_roi_label.configure(text=f"✅ 已框选: x={x} y={y} w={w2} h={h2}{rot_txt}")
                self._save_config()
            else:
                messagebox.showwarning("提示", "未选择区域")
        except ImportError:
            messagebox.showerror("错误", "需要安装opencv: pip install opencv-python")

    def _custom_roi_select(self, img, title="框选区域", init_roi=None, video_path=None):
        """自定义ROI选择器：在模板上拖动/缩放绿色框控制视频位置"""
        import cv2 as _cv2
        import tkinter as tk_win
        from PIL import Image, ImageTk
        import math
        result = {"roi": None, "rotation": 0}

        # --- 加载模板帧作为背景 ---
        tpl_img = None
        if hasattr(self, 'frame_template') and self.frame_template:
            import os as _os
            tpl_path = self.frame_template
            ext = _os.path.splitext(tpl_path)[1].lower()
            VIDEO_EXTS_LOCAL = {'.mp4', '.mkv', '.avi', '.mov', '.flv', '.wmv', '.ts', '.webm', '.m4v'}
            if ext in VIDEO_EXTS_LOCAL:
                cap_tpl = _cv2.VideoCapture(tpl_path)
                if cap_tpl.isOpened():
                    cap_tpl.set(_cv2.CAP_PROP_POS_FRAMES, 0)
                    ret, tpl_img = cap_tpl.read()
                    cap_tpl.release()
            else:
                tpl_img = _cv2.imread(tpl_path)

        bg_img = tpl_img if tpl_img is not None else img
        h_bg, w_bg = bg_img.shape[:2]

        # 缩放到屏幕大小
        screen_w = self.root.winfo_screenwidth()
        screen_h = self.root.winfo_screenheight()
        max_w = int(screen_w * 0.85)
        max_h = int(screen_h * 0.80)
        scale = min(max_w / w_bg, max_h / h_bg, 1.0)
        disp_w, disp_h = int(w_bg * scale), int(h_bg * scale)

        win = tk_win.Toplevel(self.root)
        win.title(title)
        win.geometry(f"{disp_w + 260}x{disp_h + 40}")
        win.resizable(True, True)
        win.configure(bg=C["bg"])

        # --- 左侧：Canvas显示模板 ---
        canvas_frame = tk_win.Frame(win, bg=C["bg"])
        canvas_frame.pack(side=tk_win.LEFT, fill=tk_win.BOTH, expand=True, padx=5, pady=5)

        canvas = tk_win.Canvas(canvas_frame, width=disp_w, height=disp_h, bg="black", highlightthickness=0)
        canvas.pack(fill=tk_win.BOTH, expand=True)

        # 显示模板图片
        pil_bg = Image.fromarray(_cv2.cvtColor(bg_img, _cv2.COLOR_BGR2RGB))
        pil_bg = pil_bg.resize((disp_w, disp_h), Image.LANCZOS)
        tk_bg = ImageTk.PhotoImage(pil_bg)
        canvas.create_image(0, 0, anchor="nw", image=tk_bg, tags="bg_img")
        win._keep_bg = tk_bg

        # 加载视频帧用于半透明预览
        preview_img = img
        if video_path:
            cap_prev = _cv2.VideoCapture(video_path)
            if cap_prev.isOpened():
                cap_prev.set(_cv2.CAP_PROP_POS_FRAMES, 0)
                ret, pf = cap_prev.read()
                if ret:
                    preview_img = pf
                cap_prev.release()

        # --- 右侧：控制面板 ---
        ctrl = tk_win.Frame(win, bg=C["card"], width=240)
        ctrl.pack(side=tk_win.RIGHT, fill=tk_win.Y, padx=5, pady=5)
        ctrl.pack_propagate(False)

        tk_win.Label(ctrl, text="视频位置调整", font=("Microsoft YaHei UI", 11, "bold"),
                     bg=C["card"], fg=C["text"]).pack(pady=(8, 3))
        tk_win.Label(ctrl, text="拖动绿框调整位置\n滚轮缩放大小",
                     font=("Microsoft YaHei UI", 8), bg=C["card"], fg=C["text3"]).pack(pady=(0, 5))

        # 坐标输入
        entries = {}
        fields = [("X:", "x"), ("Y:", "y"), ("W:", "w"), ("H:", "h")]
        for label_text, key in fields:
            row = tk_win.Frame(ctrl, bg=C["card"])
            row.pack(fill=tk_win.X, padx=10, pady=1)
            tk_win.Label(row, text=label_text, width=3, anchor="e",
                        bg=C["card"], fg=C["text"]).pack(side=tk_win.LEFT)
            ent = tk_win.Entry(row, width=8, font=("Consolas", 10))
            ent.pack(side=tk_win.LEFT, padx=5)
            entries[key] = ent

        # 旋转角度（只读显示，设置在主界面）
        rot_val = getattr(self, 'frame_rotation', 0)
        rot_txt = f"旋转: {rot_val}°" if rot_val else "旋转: 无"
        tk_win.Label(ctrl, text=rot_txt, font=("Microsoft YaHei UI", 9),
                     bg=C["card"], fg=C["text3"]).pack(pady=(8, 2))
        rot_var = tk_win.DoubleVar(value=rot_val)  # 保留变量供其他代码使用

        # 信息行
        info_row = tk_win.Frame(ctrl, bg=C["card"])
        info_row.pack(fill=tk_win.X, padx=10, pady=3)
        tk_win.Label(info_row, text=f"模板: {w_bg}x{h_bg}", bg=C["card"], fg=C["text3"],
                     font=("Microsoft YaHei UI", 8)).pack(side=tk_win.LEFT)

        # 视频时间轴（如果有视频）
        cap_video = None
        total_frames = 0
        if video_path:
            import os as _os2
            ext2 = _os2.path.splitext(video_path)[1].lower()
            VID_EXT2 = {'.mp4', '.mkv', '.avi', '.mov', '.flv', '.wmv', '.ts', '.webm', '.m4v'}
            if ext2 in VID_EXT2:
                cap_video = _cv2.VideoCapture(video_path)
                if cap_video.isOpened():
                    total_frames = int(cap_video.get(_cv2.CAP_PROP_FRAME_COUNT))

        if cap_video and total_frames > 1:
            tk_win.Label(ctrl, text="视频时间轴", font=("Microsoft YaHei UI", 9, "bold"),
                         bg=C["card"], fg=C["text"]).pack(pady=(8, 2))
            tl_row = tk_win.Frame(ctrl, bg=C["card"])
            tl_row.pack(fill=tk_win.X, padx=10)
            tl_label = tk_win.Label(tl_row, text="0:00 / 0:00", bg=C["card"], fg=C["text3"],
                                    font=("Consolas", 8))
            tl_label.pack()
            tl_var = tk_win.IntVar(value=0)

            def on_tl_change(val=None):
                nonlocal bg_img, tk_bg, w_bg, h_bg, disp_w, disp_h, preview_img
                fno = int(float(val))
                cap_video.set(_cv2.CAP_PROP_POS_FRAMES, fno)
                ret2, new_frame = cap_video.read()
                if ret2 and new_frame is not None:
                    bg_img = new_frame
                    preview_img = new_frame  # 同步更新预览帧
                    h_bg, w_bg = bg_img.shape[:2]
                    # 重新缩放
                    s2 = min(max_w / w_bg, max_h / h_bg, 1.0)
                    dw2, dh2 = int(w_bg * s2), int(h_bg * s2)
                    pil2 = Image.fromarray(_cv2.cvtColor(bg_img, _cv2.COLOR_BGR2RGB))
                    pil2 = pil2.resize((dw2, dh2), Image.LANCZOS)
                    tk_bg2 = ImageTk.PhotoImage(pil2)
                    canvas.delete("bg_img")
                    canvas.create_image(0, 0, anchor="nw", image=tk_bg2, tags="bg_img")
                    win._keep_bg = tk_bg2
                    # 更新时间和ROI
                    fps = cap_video.get(_cv2.CAP_PROP_FPS) or 30
                    cur_sec = fno / fps
                    tot_sec = total_frames / fps
                    tl_label.configure(text=f"{int(cur_sec//60)}:{int(cur_sec%60):02d} / {int(tot_sec//60)}:{int(tot_sec%60):02d}")
                    draw_roi()

            tl_scale = tk_win.Scale(tl_row, from_=0, to=max(1, total_frames - 1),
                                    orient=tk_win.HORIZONTAL, variable=tl_var,
                                    bg=C["card"], fg=C["text"], highlightthickness=0,
                                    troughcolor=C["bg"], showvalue=False, length=180,
                                    command=on_tl_change)
            tl_scale.pack(fill=tk_win.X)

            # 快速跳转按钮
            tl_btns = tk_win.Frame(ctrl, bg=C["card"])
            tl_btns.pack(fill=tk_win.X, padx=10, pady=2)
            for frac, lbl in [(0, "开头"), (0.25, "25%"), (0.5, "中间"), (0.75, "75%"), (1.0, "末尾")]:
                def fb(f=frac):
                    tl_var.set(int(f * (total_frames - 1)))
                    on_tl_change(tl_var.get())
                tk_win.Button(tl_btns, text=lbl, command=fb, bg=C["btn"], fg=C["text"],
                             relief="flat", width=4, font=("Microsoft YaHei UI", 7)).pack(side=tk_win.LEFT, padx=1)

        # 预设按钮
        tk_win.Label(ctrl, text="快速预设", font=("Microsoft YaHei UI", 9, "bold"),
                     bg=C["card"], fg=C["text"]).pack(pady=(8, 2))
        presets = [
            ("全屏", (0, 0, w_bg, h_bg)),
            ("居中50%", (w_bg//4, h_bg//4, w_bg//2, h_bg//2)),
            ("居中75%", (w_bg//8, h_bg//8, w_bg*3//4, h_bg*3//4)),
        ]
        for pname, proi in presets:
            def cb(r=proi):
                cur[:] = list(r)
                has_box[0] = True
                update_entries()
                draw_roi()
            tk_win.Button(ctrl, text=pname, command=cb, bg=C["btn"], fg=C["text"],
                         relief="flat", padx=5, pady=1, font=("Microsoft YaHei UI", 8)).pack(fill=tk_win.X, padx=10, pady=1)

        # --- ROI状态（初始为空，用户自己拉框） ---
        cur = [0, 0, 0, 0]  # 无框状态
        has_box = [False]    # 是否已画框

        def update_entries():
            for k, v in zip(["x", "y", "w", "h"], cur):
                entries[k].delete(0, "end")
                entries[k].insert(0, str(int(v)))

        def draw_roi():
            """绘制绿色选框"""
            canvas.delete("roi_shape")
            canvas.delete("preview_overlay")
            if not has_box[0]:
                return  # 无框时不绘制
            sx, sy = cur[0] * scale, cur[1] * scale
            sw, sh = cur[2] * scale, cur[3] * scale
            if sw < 2 or sh < 2:
                return
            # 绿色矩形框
            canvas.create_rectangle(sx, sy, sx+sw, sy+sh,
                                    outline="#00ff88", width=2, dash=(5, 3),
                                    tags="roi_shape")
            # 四角小方块
            for cx, cy in [(sx, sy), (sx+sw, sy), (sx+sw, sy+sh), (sx, sy+sh)]:
                canvas.create_rectangle(cx-4, cy-4, cx+4, cy+4,
                                    fill="#00ff88", outline="white", width=1,
                                    tags="roi_shape")

        def on_entry_change(e=None):
            try:
                for i, k in enumerate(["x", "y", "w", "h"]):
                    cur[i] = int(entries[k].get())
                cur[2] = max(10, min(cur[2], w_bg - cur[0]))
                cur[3] = max(10, min(cur[3], h_bg - cur[1]))
                cur[0] = max(0, min(cur[0], w_bg - 10))
                cur[1] = max(0, min(cur[1], h_bg - 10))
                if cur[2] > 10 and cur[3] > 10:
                    has_box[0] = True
                draw_roi()
            except:
                pass

        for k in entries:
            entries[k].bind("<Return>", on_entry_change)
            entries[k].bind("<FocusOut>", on_entry_change)

        # 加载初始ROI
        if init_roi and len(init_roi) >= 4:
            cur[0] = init_roi[0]
            cur[1] = init_roi[1]
            cur[2] = init_roi[2]
            cur[3] = init_roi[3]
            has_box[0] = True
        update_entries()
        if has_box[0]:
            draw_roi()

        # --- 鼠标交互：画框 + 拖动移动 + 边框拖拽调整 + 滚轮缩放 ---
        draw_state = {"mode": "none", "sx": 0, "sy": 0, "edge": None}  # mode: none/draw/drag/resize

        EDGE_MARGIN = 12  # 边框检测范围(px)

        def _detect_edge(mx, my):
            """检测鼠标在框的哪个边/角，返回方向字符串"""
            if not has_box[0]:
                return None
            bx, by = cur[0]*scale, cur[1]*scale
            bw, bh = cur[2]*scale, cur[3]*scale
            m = EDGE_MARGIN
            in_x = bx - m <= mx <= bx + bw + m
            in_y = by - m <= my <= by + bh + m
            if not (in_x and in_y):
                return None
            # 四个角优先
            near_left = abs(mx - bx) < m
            near_right = abs(mx - (bx+bw)) < m
            near_top = abs(my - by) < m
            near_bottom = abs(my - (by+bh)) < m
            if near_left and near_top: return "nw"
            if near_right and near_top: return "ne"
            if near_left and near_bottom: return "sw"
            if near_right and near_bottom: return "se"
            if near_left: return "w"
            if near_right: return "e"
            if near_top: return "n"
            if near_bottom: return "s"
            return None  # 框内部 → 拖动

        def _update_cursor(mx, my):
            """根据鼠标位置更新光标"""
            edge = _detect_edge(mx, my)
            cursors = {"nw": "top_left_corner", "ne": "top_right_corner",
                       "sw": "bottom_left_corner", "se": "bottom_right_corner",
                       "n": "sb_v_double_arrow", "s": "sb_v_double_arrow",
                       "w": "sb_h_double_arrow", "e": "sb_h_double_arrow"}
            canvas.configure(cursor=cursors.get(edge, "arrow") if edge is not None else
                           ("fleur" if has_box[0] and _detect_edge(mx, my) is None and
                            cur[0]*scale-10 <= mx <= (cur[0]+cur[2])*scale+10 and
                            cur[1]*scale-10 <= my <= (cur[1]+cur[3])*scale+10 else "crosshair"))

        def on_motion(e):
            """鼠标移动时更新光标"""
            _update_cursor(e.x, e.y)

        def on_press(e):
            print(f"[ROI] on_press: has_box={has_box[0]}, cur={cur}, mouse=({e.x},{e.y})")
            if has_box[0]:
                edge = _detect_edge(e.x, e.y)
                if edge is not None:
                    # 点击在边框附近 → 调整大小
                    draw_state["mode"] = "resize"
                    draw_state["edge"] = edge
                    draw_state["sx"] = e.x
                    draw_state["sy"] = e.y
                    draw_state["orig_cur"] = list(cur)  # 保存原始值
                    print(f"[ROI] -> RESIZE mode, edge={edge}")
                    return
                # 检查是否在框内 → 拖动
                bx, by = cur[0]*scale, cur[1]*scale
                bw, bh = cur[2]*scale, cur[3]*scale
                if bx <= e.x <= bx+bw and by <= e.y <= by+bh:
                    draw_state["mode"] = "drag"
                    draw_state["sx"] = e.x
                    draw_state["sy"] = e.y
                    print(f"[ROI] -> DRAG mode")
                    return
            # 框外点击 → 开始画新框
            draw_state["mode"] = "draw"
            draw_state["sx"] = e.x
            draw_state["sy"] = e.y
            has_box[0] = True
            cur[0] = int(e.x / scale)
            cur[1] = int(e.y / scale)
            cur[2] = 1
            cur[3] = 1
            print(f"[ROI] -> DRAW mode, cur={cur}")
            update_entries()
            draw_roi()

        def on_drag(e):
            if draw_state["mode"] == "draw":
                # 画框：从起点到当前位置
                x1, y1 = draw_state["sx"], draw_state["sy"]
                x2, y2 = e.x, e.y
                left = int(min(x1, x2) / scale)
                top = int(min(y1, y2) / scale)
                right = int(max(x1, x2) / scale)
                bottom = int(max(y1, y2) / scale)
                cur[0] = max(0, left)
                cur[1] = max(0, top)
                cur[2] = max(10, min(right - cur[0], w_bg - cur[0]))
                cur[3] = max(10, min(bottom - cur[1], h_bg - cur[1]))
                update_entries()
                draw_roi()
            elif draw_state["mode"] == "drag":
                dx = int((e.x - draw_state["sx"]) / scale)
                dy = int((e.y - draw_state["sy"]) / scale)
                cur[0] = max(0, min(cur[0] + dx, w_bg - cur[2]))
                cur[1] = max(0, min(cur[1] + dy, h_bg - cur[3]))
                draw_state["sx"] = e.x
                draw_state["sy"] = e.y
                update_entries()
                draw_roi()
            elif draw_state["mode"] == "resize":
                dx = int((e.x - draw_state["sx"]) / scale)
                dy = int((e.y - draw_state["sy"]) / scale)
                orig = draw_state["orig_cur"]
                edge = draw_state["edge"]
                # 根据拖拽的边调整
                if "e" in edge:
                    cur[2] = max(20, min(orig[2] + dx, w_bg - cur[0]))
                if "w" in edge:
                    new_x = max(0, min(orig[0] + dx, orig[0] + orig[2] - 20))
                    cur[2] = max(20, orig[2] + (orig[0] - new_x))
                    cur[0] = new_x
                if "s" in edge:
                    cur[3] = max(20, min(orig[3] + dy, h_bg - cur[1]))
                if "n" in edge:
                    new_y = max(0, min(orig[1] + dy, orig[1] + orig[3] - 20))
                    cur[3] = max(20, orig[3] + (orig[1] - new_y))
                    cur[1] = new_y
                update_entries()
                draw_roi()

        def on_release(e):
            if draw_state["mode"] == "draw":
                # 画框结束，确保最小尺寸
                if cur[2] < 20 or cur[3] < 20:
                    has_box[0] = False
                    cur[:] = [0, 0, 0, 0]
                    update_entries()
                    draw_roi()
            draw_state["mode"] = "none"

        def on_zoom(e):
            """滚轮缩放选框大小（保持中心不变）"""
            if not has_box[0]:
                return
            if hasattr(e, 'delta'):
                up = e.delta > 0
            else:
                up = (e.num == 4)
            factor = 1.1 if up else 1/1.1
            cx2, cy2 = cur[0] + cur[2]/2, cur[1] + cur[3]/2
            new_w = max(50, min(int(cur[2] * factor), w_bg))
            new_h = max(50, min(int(cur[3] * factor), h_bg))
            cur[0] = max(0, min(int(cx2 - new_w/2), w_bg - new_w))
            cur[1] = max(0, min(int(cy2 - new_h/2), h_bg - new_h))
            cur[2] = new_w
            cur[3] = new_h
            update_entries()
            draw_roi()

        canvas.bind("<ButtonPress-1>", on_press)
        canvas.bind("<B1-Motion>", on_drag)
        canvas.bind("<ButtonRelease-1>", on_release)
        canvas.bind("<Motion>", on_motion)
        canvas.bind("<MouseWheel>", on_zoom)
        canvas.bind("<Button-4>", on_zoom)
        canvas.bind("<Button-5>", on_zoom)

        # --- 确认/取消/清除 ---
        btn_frame = tk_win.Frame(ctrl, bg=C["card"])
        btn_frame.pack(side=tk_win.BOTTOM, fill=tk_win.X, padx=10, pady=8)

        def on_clear():
            """清除当前框，重新开始画"""
            has_box[0] = False
            cur[:] = [0, 0, 0, 0]
            update_entries()
            draw_roi()

        tk_win.Button(btn_frame, text="清除重画", command=on_clear, bg=C["warning"], fg="#111",
                     font=("Microsoft YaHei UI", 9), relief="flat", padx=10, pady=2).pack(fill=tk_win.X, pady=(0, 4))

        def on_ok():
            print(f"[ROI] on_ok: has_box={has_box[0]}, cur={cur}")
            if not has_box[0] or cur[2] < 10 or cur[3] < 10:
                result["roi"] = None
            else:
                result["roi"] = tuple(int(v) for v in cur)
            result["rotation"] = getattr(self, 'frame_rotation', 0)  # 从主界面设置读取
            print(f"[ROI] result={result}")
            win.destroy()

        def on_cancel():
            win.destroy()

        tk_win.Button(btn_frame, text="确认", command=on_ok, bg=C["success"], fg="#111",
                     font=("Microsoft YaHei UI", 10, "bold"), relief="flat", padx=15, pady=4).pack(fill=tk_win.X, pady=2)
        tk_win.Button(btn_frame, text="取消", command=on_cancel, bg=C["danger"], fg="white",
                     relief="flat", padx=15, pady=2).pack(fill=tk_win.X, pady=1)

        tk_win.Label(ctrl, text="左键拉框 | 框内拖动 | 边框拖拽调整 | 滚轮缩放",
                     bg=C["card"], fg=C["text3"], font=("Microsoft YaHei UI", 7)).pack(side=tk_win.BOTTOM, pady=2)

        win.grab_set()
        win.focus_force()
        canvas.focus_set()
        win.lift()
        win.wait_window()
        return result

    def _build_pip_page(self):
        card = self._card(self.content, padx=12, pady=10)

        if HAS_CTK:
            ctk.CTkLabel(card, text="模板图片", font=("Microsoft YaHei UI", 12, "bold"),
                         text_color=C["text"]).pack(anchor="w")
            ctk.CTkLabel(card, text="选择背景模板，然后框选各区域",
                         font=("Microsoft YaHei UI", 9), text_color=C["text3"]).pack(anchor="w", pady=(2, 8))
        else:
            tk.Label(card, text="模板图片", font=("Microsoft YaHei UI", 12, "bold"),
                     bg=C["card"], fg=C["text"]).pack(anchor="w")
            tk.Label(card, text="选择背景模板，然后框选各区域",
                     font=("Microsoft YaHei UI", 9), bg=C["card"], fg=C["text3"]).pack(anchor="w", pady=(2, 8))

        tr = tk.Frame(card, bg=C["card"])
        tr.pack(fill=tk.X)
        if HAS_CTK:
            self.pip_template_label = ctk.CTkLabel(tr, text="未选择模板", font=("Consolas", 10),
                                                    fg_color=C["input"], text_color=C["text3"],
                                                    corner_radius=4, anchor="w", padx=10, pady=8)
        else:
            self.pip_template_label = tk.Label(tr, text="未选择模板", font=("Consolas", 10),
                                               bg=C["input"], fg=C["text3"], anchor="w", padx=10, pady=8)
        self.pip_template_label.pack(side=tk.LEFT, fill=tk.X, expand=True)
        self._btn(tr, "选择模板", self._pip_load_template, "primary").pack(side=tk.LEFT, padx=(8, 0))
        self._btn(tr, "保存", lambda: (self._save_config(), messagebox.showinfo("保存", "模板和区域设置已保存！")),
                  "success").pack(side=tk.LEFT, padx=(8, 0))
        self._btn(tr, "预览", self._pip_preview, "btn").pack(side=tk.LEFT, padx=(8, 0))

        rr = tk.Frame(card, bg=C["card"])
        rr.pack(fill=tk.X, pady=(10, 0))
        for name, txt in [("left", "左区域"), ("center", "中区域"), ("right", "右区域")]:
            self._btn(rr, f"框选{txt}", lambda n=name: self._pip_select_region(n), "btn").pack(side=tk.LEFT, padx=(0, 8))
        if HAS_CTK:
            self.pip_region_label = ctk.CTkLabel(card, text="", font=("Consolas", 10), text_color=C["text2"])
        else:
            self.pip_region_label = tk.Label(card, text="", font=("Consolas", 10), bg=C["card"], fg=C["text2"])
        self.pip_region_label.pack(anchor="w", pady=(6, 0))

        # 恢复数据显示
        if self.pip_template:
            if HAS_CTK:
                self.pip_template_label.configure(text=os.path.basename(self.pip_template), text_color=C["text"])
            else:
                self._configure_label(self.pip_template_label, text=os.path.basename(self.pip_template), fg=C["text"])
        if self.pip_regions:
            txts = [f"{k}: {v}" for k, v in self.pip_regions.items()]
            self.pip_region_label.configure(text="✅ " + " | ".join(txts))

        # 左/右装饰视频（PIP特有）
        decor_frame = tk.Frame(self.content, bg=C["card"], padx=16, pady=8)
        decor_frame.pack(fill=tk.X, pady=(0, 6))
        if HAS_CTK:
            ctk.CTkLabel(decor_frame, text="装饰视频（可选）", font=("Microsoft YaHei UI", 10, "bold"),
                         text_color=C["text"]).pack(anchor="w")
        else:
            tk.Label(decor_frame, text="🎨 装饰视频（可选）", font=("Microsoft YaHei UI", 10, "bold"),
                     bg=C["card"], fg=C["text"]).pack(anchor="w")
        decor_row = tk.Frame(decor_frame, bg=C["card"])
        decor_row.pack(fill=tk.X, pady=4)
        if HAS_CTK:
            self.pip_left_label = ctk.CTkLabel(decor_row, text="左装饰: 无", font=("Microsoft YaHei UI", 9), text_color=C["text3"])
        else:
            self.pip_left_label = tk.Label(decor_row, text="左装饰: 无", font=("Microsoft YaHei UI", 9), bg=C["card"], fg=C["text3"])
        self.pip_left_label.pack(side=tk.LEFT, padx=(0, 10))
        self._btn(decor_row, "选择左", lambda: self._pip_select_decor("left"), "btn").pack(side=tk.LEFT, padx=(0, 16))
        if HAS_CTK:
            self.pip_right_label = ctk.CTkLabel(decor_row, text="右装饰: 无", font=("Microsoft YaHei UI", 9), text_color=C["text3"])
        else:
            self.pip_right_label = tk.Label(decor_row, text="右装饰: 无", font=("Microsoft YaHei UI", 9), bg=C["card"], fg=C["text3"])
        self.pip_right_label.pack(side=tk.LEFT, padx=(0, 10))
        self._btn(decor_row, "选择右", lambda: self._pip_select_decor("right"), "btn").pack(side=tk.LEFT)
        # 恢复装饰视频显示
        if self.pip_left_files:
            if HAS_CTK:
                self.pip_left_label.configure(text=f"左装饰: {os.path.basename(self.pip_left_files[0])}", text_color=C["text"])
            else:
                self._configure_label(self.pip_left_label, text=f"左装饰: {os.path.basename(self.pip_left_files[0])}", fg=C["text"])
        if self.pip_right_files:
            if HAS_CTK:
                self.pip_right_label.configure(text=f"右装饰: {os.path.basename(self.pip_right_files[0])}", text_color=C["text"])
            else:
                self._configure_label(self.pip_right_label, text=f"右装饰: {os.path.basename(self.pip_right_files[0])}", fg=C["text"])

        # 分段/分批选项
        seg_card = tk.Frame(self.content, bg=C["card"], padx=16, pady=8)
        seg_card.pack(fill=tk.X, pady=(0, 6))
        seg_row = tk.Frame(seg_card, bg=C["card"])
        seg_row.pack(fill=tk.X)
        if HAS_CTK:
            ctk.CTkCheckBox(seg_row, text="超长视频分段处理", variable=self.segment_var,
                           font=("Microsoft YaHei UI", 10),
                           fg_color=C["primary"], hover_color=C["btn_hover"],
                           text_color=C["text"], corner_radius=4,
                           command=self._toggle_segment).pack(side=tk.LEFT)
        else:
            tk.Checkbutton(seg_row, text="🔪 超长视频分段处理", variable=self.segment_var,
                           font=("Microsoft YaHei UI", 10), bg=C["card"], fg=C["text"],
                           selectcolor=C["primary"], activebackground=C["card"],
                           command=self._toggle_segment).pack(side=tk.LEFT)
        tk.Label(seg_row, text="  每段时长:", font=("Microsoft YaHei UI", 10),
                 bg=C["card"], fg=C["text"]).pack(side=tk.LEFT, padx=(10, 2))
        self.seg_entry = tk.Entry(seg_row, textvariable=self.segment_minutes_var,
                                  width=5, font=("Microsoft YaHei UI", 10))
        self.seg_entry.pack(side=tk.LEFT)
        tk.Label(seg_row, text="分钟", font=("Microsoft YaHei UI", 10),
                 bg=C["card"], fg=C["text"]).pack(side=tk.LEFT, padx=(2, 0))
        tk.Label(seg_card, text="💡 超过此时长自动分段处理后合并，建议90-120分钟，避免内存不足",
                 font=("Microsoft YaHei UI", 9), bg=C["card"], fg=C["text3"]).pack(anchor="w", pady=(2, 0))

        batch_card = tk.Frame(self.content, bg=C["card"], padx=16, pady=8)
        batch_card.pack(fill=tk.X, pady=(0, 6))
        batch_row = tk.Frame(batch_card, bg=C["card"])
        batch_row.pack(fill=tk.X)
        if HAS_CTK:
            ctk.CTkCheckBox(batch_row, text="分批次输出（超长视频自动按集数分组）", variable=self.batch_output_var,
                           font=("Microsoft YaHei UI", 10),
                           fg_color=C["primary"], hover_color=C["btn_hover"],
                           text_color=C["text"], corner_radius=4,
                           command=self._toggle_batch).pack(side=tk.LEFT)
        else:
            tk.Checkbutton(batch_row, text="📦 分批次输出（超长视频自动按集数分组）", variable=self.batch_output_var,
                           font=("Microsoft YaHei UI", 10), bg=C["card"], fg=C["text"],
                           selectcolor=C["primary"], activebackground=C["card"],
                           command=self._toggle_batch).pack(side=tk.LEFT)
        tk.Label(batch_row, text="  每批集数:", font=("Microsoft YaHei UI", 10),
                 bg=C["card"], fg=C["text"]).pack(side=tk.LEFT, padx=(10, 2))
        self.batch_entry = tk.Entry(batch_row, textvariable=self.batch_episodes_var,
                                    width=5, font=("Microsoft YaHei UI", 10))
        self.batch_entry.pack(side=tk.LEFT)
        tk.Label(batch_row, text="集", font=("Microsoft YaHei UI", 10),
                 bg=C["card"], fg=C["text"]).pack(side=tk.LEFT, padx=(2, 0))
        tk.Label(batch_card, text="💡 超过10小时自动按集数分批，每批输出独立文件",
                 font=("Microsoft YaHei UI", 9), bg=C["card"], fg=C["text3"]).pack(anchor="w", pady=(2, 0))

    def _toggle_segment(self):
        state = "normal" if self.segment_var.get() else "disabled"
        self.seg_entry.configure(state=state)

    def _toggle_batch(self):
        state = "normal" if self.batch_output_var.get() else "disabled"
        self.batch_entry.configure(state=state)

    def _pip_load_template(self):
        p = filedialog.askopenfilename(filetypes=[("图片", "*.png *.jpg *.jpeg *.bmp")])
        if p:
            self.pip_template = p
            self._configure_label(self.pip_template_label, text=os.path.basename(p), fg=C["text"])
            self._save_config()

    def _pip_select_region(self, name):
        if not self.pip_template:
            messagebox.showwarning("提示", "请先选择模板图片"); return
        try:
            import cv2
            from PIL import Image, ExifTags
            pil_img = Image.open(self.pip_template)
            try:
                exif = pil_img._getexif()
                if exif:
                    for tag, val in exif.items():
                        if ExifTags.TAGS.get(tag) == 'Orientation':
                            if val == 3: pil_img = pil_img.rotate(180, expand=True)
                            elif val == 6: pil_img = pil_img.rotate(270, expand=True)
                            elif val == 8: pil_img = pil_img.rotate(90, expand=True)
                            break
            except: pass
            img = cv2.cvtColor(np.array(pil_img), cv2.COLOR_RGB2BGR)
            if img is None:
                messagebox.showerror("错误", "无法读取模板图片"); return
            init = self.pip_regions.get(name)
            roi = self._custom_roi_select(img, f"框选{name}", init_roi=init)
            if roi and roi.get("roi"):
                self.pip_regions[name] = roi["roi"]
                txts = [f"{k}: {v}" for k, v in self.pip_regions.items()]
                self.pip_region_label.configure(text="✅ " + " | ".join(txts))
                self._save_config()
            else:
                messagebox.showwarning("提示", f"未选择{name}区域")
        except ImportError:
            messagebox.showerror("错误", "需要安装opencv: pip install opencv-python")

    def _pip_select_decor(self, side):
        """选择左/右装饰视频"""
        p = filedialog.askopenfilename(filetypes=[("视频", "*.mp4 *.mkv *.avi *.flv *.ts")])
        if p:
            if side == "left":
                self.pip_left_files = [p]
                self._configure_label(self.pip_left_label, text=f"左装饰: {os.path.basename(p)}", fg=C["text"])
            else:
                self.pip_right_files = [p]
                self._configure_label(self.pip_right_label, text=f"右装饰: {os.path.basename(p)}", fg=C["text"])
            self._save_config()

    def _preview_layout(self, mode="pip"):
        """预览布局：在模板图上叠加区域框"""
        try:
            import cv2
            from PIL import Image, ImageTk, ExifTags
        except ImportError:
            messagebox.showerror("错误", "需要安装 opencv 和 Pillow:\npip install opencv-python Pillow")
            return

        if mode == "pip":
            if not self.pip_template:
                messagebox.showwarning("提示", "请先选择模板图片")
                return
            if not self.pip_regions:
                messagebox.showwarning("提示", "请先框选至少一个区域")
                return
            template_path = self.pip_template
            regions = self.pip_regions
        else:  # frame
            if not self.frame_template:
                messagebox.showwarning("提示", "请先选择模板图片")
                return
            if not self.frame_roi:
                messagebox.showwarning("提示", "请先框选视频区域")
                return
            template_path = self.frame_template
            regions = {"video": self.frame_roi}

        # 读取模板图片
        ext = os.path.splitext(template_path)[1].lower()
        if ext in ('.mp4', '.mkv', '.avi', '.flv', '.ts'):
            cap = cv2.VideoCapture(template_path)
            ret, img = cap.read()
            cap.release()
            if not ret:
                messagebox.showerror("错误", "无法读取视频模板")
                return
        else:
            pil_img = Image.open(template_path)
            try:
                exif = pil_img._getexif()
                if exif:
                    for tag, val in exif.items():
                        if ExifTags.TAGS.get(tag) == 'Orientation':
                            if val == 3: pil_img = pil_img.rotate(180, expand=True)
                            elif val == 6: pil_img = pil_img.rotate(270, expand=True)
                            elif val == 8: pil_img = pil_img.rotate(90, expand=True)
                            break
            except:
                pass
            img = cv2.cvtColor(np.array(pil_img), cv2.COLOR_RGB2BGR)

        if img is None:
            messagebox.showerror("错误", "无法读取模板图片")
            return

        # 在图片上绘制区域
        overlay = img.copy()
        colors = {
            "left": (76, 154, 255),    # 蓝色
            "center": (78, 205, 196),  # 绿色
            "right": (255, 107, 107),  # 红色
            "video": (78, 205, 196),   # 绿色（套框模式）
        }
        for name, (x, y, w, h) in regions.items():
            color = colors.get(name, (255, 255, 255))
            rot = getattr(self, 'frame_rotation', 0)
            if rot != 0 and name == "video":
                import math as _math
                cx, cy = x + w/2, y + h/2
                rad = _math.radians(rot)
                cos_a, sin_a = _math.cos(rad), _math.sin(rad)
                corners = [(x, y), (x+w, y), (x+w, y+h), (x, y+h)]
                rotated_pts = []
                for px, py in corners:
                    dx, dy = px - cx, py - cy
                    rx = int(cx + dx * cos_a - dy * sin_a)
                    ry = int(cy + dx * sin_a + dy * cos_a)
                    rotated_pts.append([rx, ry])
                pts = np.array(rotated_pts, dtype=np.int32)
                overlay_poly = img.copy()
                cv2.fillPoly(overlay_poly, [pts], color)
                cv2.addWeighted(overlay_poly, 0.2, img, 0.8, 0, img)
                cv2.polylines(img, [pts], True, color, 3)
                label = f"{name} ({w}x{h}) rot{rot}°"
                (tw, th), _ = cv2.getTextSize(label, cv2.FONT_HERSHEY_SIMPLEX, 0.7, 2)
                cv2.rectangle(img, (x, y - th - 10), (x + tw + 8, y), color, -1)
                cv2.putText(img, label, (x + 4, y - 6), cv2.FONT_HERSHEY_SIMPLEX, 0.7, (0, 0, 0), 2)
            else:
                cv2.rectangle(overlay, (x, y), (x + w, y + h), color, -1)
                cv2.rectangle(img, (x, y), (x + w, y + h), color, 3)
                label = f"{name} ({w}x{h})"
                (tw, th), _ = cv2.getTextSize(label, cv2.FONT_HERSHEY_SIMPLEX, 0.7, 2)
                cv2.rectangle(img, (x, y - th - 10), (x + tw + 8, y), color, -1)
                cv2.putText(img, label, (x + 4, y - 6), cv2.FONT_HERSHEY_SIMPLEX, 0.7, (0, 0, 0), 2)

        # 混合透明
        cv2.addWeighted(overlay, 0.2, img, 0.8, 0, img)

        # 显示预览窗口
        h_img, w_img = img.shape[:2]
        screen_w = self.root.winfo_screenwidth()
        screen_h = self.root.winfo_screenheight()
        scale = min((screen_w - 100) / w_img, (screen_h - 150) / h_img, 1.0)
        disp_w, disp_h = int(w_img * scale), int(h_img * scale)

        preview_win = tk.Toplevel(self.root)
        preview_win.title(f"布局预览 - {mode.upper()}")
        preview_win.configure(bg=C["bg"])
        preview_win.geometry(f"{disp_w + 20}x{disp_h + 60}")

        # 标题
        title_text = f"模板: {os.path.basename(template_path)} | 区域: {len(regions)}个"
        if HAS_CTK:
            ctk.CTkLabel(preview_win, text=title_text, font=("Microsoft YaHei UI", 11),
                         text_color=C["text"]).pack(pady=(8, 4))
        else:
            tk.Label(preview_win, text=title_text, font=("Microsoft YaHei UI", 11),
                     bg=C["bg"], fg=C["text"]).pack(pady=(8, 4))

        # 图片
        img_rgb = cv2.cvtColor(img, cv2.COLOR_BGR2RGB)
        pil_preview = Image.fromarray(img_rgb)
        pil_preview = pil_preview.resize((disp_w, disp_h), Image.LANCZOS)
        tk_img = ImageTk.PhotoImage(pil_preview)

        canvas = tk.Canvas(preview_win, width=disp_w, height=disp_h,
                          bg=C["bg"], highlightthickness=0)
        canvas.pack(padx=10, pady=(0, 10))
        canvas.create_image(0, 0, anchor="nw", image=tk_img)
        canvas._tk_img = tk_img  # 防止GC回收

        # 图例
        legend_frame = tk.Frame(preview_win, bg=C["bg"])
        legend_frame.pack(pady=(0, 8))
        for name, color_bgr in colors.items():
            if name not in regions:
                continue
            color_hex = f"#{color_bgr[2]:02x}{color_bgr[1]:02x}{color_bgr[0]:02x}"
            dot = tk.Canvas(legend_frame, width=12, height=12, bg=C["bg"], highlightthickness=0)
            dot.pack(side=tk.LEFT, padx=(8, 2))
            dot.create_oval(2, 2, 10, 10, fill=color_hex, outline="")
            tk.Label(legend_frame, text=name, font=("Microsoft YaHei UI", 9),
                     bg=C["bg"], fg=C["text2"]).pack(side=tk.LEFT, padx=(0, 12))

    def _frame_preview(self):
        """套框模式预览"""
        self._preview_layout(mode="frame")

    def _pip_preview(self):
        """画中画模式预览"""
        self._preview_layout(mode="pip")

    # ═══════════════════════════════════════
    #  页面3: 横转竖
    # ═══════════════════════════════════════
    def _build_rotate_page(self):
        card = self._card(self.content, padx=10, pady=8)

        if HAS_CTK:
            ctk.CTkLabel(card, text="横屏转竖屏（旋转90°）", font=("Microsoft YaHei UI", 11, "bold"),
                         text_color=C["text"]).pack(anchor="w")
            ctk.CTkLabel(card, text="1920x1080 -> 1080x1920，视频旋转90°",
                         font=("Consolas", 9), text_color=C["text2"]).pack(anchor="w", pady=(2, 8))
        else:
            tk.Label(card, text="🔄 横屏转竖屏（旋转90°）", font=("Microsoft YaHei UI", 11, "bold"),
                     bg=C["card"], fg=C["text"]).pack(anchor="w")
            tk.Label(card, text="1920×1080 → 1080×1920，视频旋转90°",
                     font=("Consolas", 9), bg=C["card"], fg=C["text2"]).pack(anchor="w", pady=(2, 8))

        rr = tk.Frame(card, bg=C["card"])
        rr.pack(fill=tk.X)
        if HAS_CTK:
            ctk.CTkLabel(rr, text="旋转方向:", font=("Microsoft YaHei UI", 10), text_color=C["text"]).pack(side=tk.LEFT)
        else:
            tk.Label(rr, text="旋转方向:", font=("Microsoft YaHei UI", 10), bg=C["card"], fg=C["text"]).pack(side=tk.LEFT)
        tk.Radiobutton(rr, text="顺时针90°", variable=self.rotate_dir, value="cw",
                       font=("Microsoft YaHei UI", 10), bg=C["card"], fg=C["text1"],
                       selectcolor=C["card"], activebackground=C["card"]).pack(side=tk.LEFT, padx=10)
        tk.Radiobutton(rr, text="逆时针90°", variable=self.rotate_dir, value="ccw",
                       font=("Microsoft YaHei UI", 10), bg=C["card"]).pack(side=tk.LEFT, padx=10)

    # ═══════════════════════════════════════
    #  页面3.5: 超分辨率（独立功能区）
    # ═══════════════════════════════════════
    def _build_sr_page(self):
        # 确保变量存在（流水线也可能用到）
        if not hasattr(self, 'sr_tool_var'):
            self.sr_tool_var = tk.StringVar(value="animejanai")
        if not hasattr(self, 'sr_scale_var'):
            self.sr_scale_var = tk.IntVar(value=2)

        card = self._card(self.content, padx=10, pady=8)

        if HAS_CTK:
            ctk.CTkLabel(card, text="超分辨率 - 视频画质放大", font=("Microsoft YaHei UI", 11, "bold"),
                         text_color=C["text"]).pack(anchor="w")
            ctk.CTkLabel(card, text="支持 AnimeJaNai (推荐) / Video2X快",
                         font=("Consolas", 9), text_color=C["text2"]).pack(anchor="w", pady=(2, 8))
        else:
            tk.Label(card, text="超分辨率 - 视频画质放大", font=("Microsoft YaHei UI", 11, "bold"),
                     bg=C["card"], fg=C["text"]).pack(anchor="w")
            tk.Label(card, text="支持 AnimeJaNai (推荐) / Video2X快",
                     font=("Consolas", 9), bg=C["card"], fg=C["text2"]).pack(anchor="w", pady=(2, 8))

        # 工具选择
        tool_card = self._card(self.content, padx=10, pady=8)
        if HAS_CTK:
            ctk.CTkLabel(tool_card, text="超分工具", font=("Microsoft YaHei UI", 10, "bold"),
                         text_color=C["text"]).pack(anchor="w")
        else:
            tk.Label(tool_card, text="超分工具", font=("Microsoft YaHei UI", 10, "bold"),
                     bg=C["card"], fg=C["text"]).pack(anchor="w")

        trow = tk.Frame(tool_card, bg=C["card"])
        trow.pack(fill=tk.X, pady=(4, 0))
        tools = [("AnimeJaNai (推荐)", "animejanai"), ("Video2X快", "video2x_fast"), ("ffmpeg超分", "ffmpeg_sr")]
        if HAS_CTK:
            for txt, val in tools:
                ctk.CTkRadioButton(trow, text=txt, variable=self.sr_tool_var, value=val,
                                   font=("Microsoft YaHei UI", 10), text_color=C["text"]).pack(side=tk.LEFT, padx=(0, 12))
        else:
            for txt, val in tools:
                tk.Radiobutton(trow, text=txt, variable=self.sr_tool_var, value=val,
                              font=("Microsoft YaHei UI", 10), bg=C["card"], fg=C["text"],
                              selectcolor=C["card"], activebackground=C["card"]).pack(side=tk.LEFT, padx=(0, 12))

        # 倍率选择
        srow = tk.Frame(tool_card, bg=C["card"])
        srow.pack(fill=tk.X, pady=(6, 0))
        if HAS_CTK:
            ctk.CTkLabel(srow, text="放大倍率:", font=("Microsoft YaHei UI", 10),
                         text_color=C["text"]).pack(side=tk.LEFT)
            ctk.CTkRadioButton(srow, text="2x (1080p→4K)", variable=self.sr_scale_var, value=2,
                               font=("Microsoft YaHei UI", 10), text_color=C["text"]).pack(side=tk.LEFT, padx=8)
            ctk.CTkRadioButton(srow, text="4x (720p→4K)", variable=self.sr_scale_var, value=4,
                               font=("Microsoft YaHei UI", 10), text_color=C["text"]).pack(side=tk.LEFT, padx=8)
        else:
            tk.Label(srow, text="放大倍率:", font=("Microsoft YaHei UI", 10),
                     bg=C["card"], fg=C["text"]).pack(side=tk.LEFT)
            tk.Radiobutton(srow, text="2x (1080p→4K)", variable=self.sr_scale_var, value=2,
                          font=("Microsoft YaHei UI", 10), bg=C["card"], fg=C["text"],
                          selectcolor=C["card"], activebackground=C["card"]).pack(side=tk.LEFT, padx=8)
            tk.Radiobutton(srow, text="4x (720p→4K)", variable=self.sr_scale_var, value=4,
                          font=("Microsoft YaHei UI", 10), bg=C["card"], fg=C["text"],
                          selectcolor=C["card"], activebackground=C["card"]).pack(side=tk.LEFT, padx=8)

        # 插帧选项（同一卡片）
        interp_row = tk.Frame(tool_card, bg=C["card"])
        interp_row.pack(fill=tk.X, pady=(6, 0))

        self.enable_interp_var = tk.BooleanVar(value=False)
        if HAS_CTK:
            ctk.CTkCheckBox(interp_row, text="启用插帧", variable=self.enable_interp_var,
                           font=("Microsoft YaHei UI", 10), text_color=C["text"],
                           fg_color=C["primary"], hover_color=C["primary_dark"],
                           corner_radius=4, border_width=2).pack(side=tk.LEFT)
            ctk.CTkLabel(interp_row, text="目标帧率:", font=("Microsoft YaHei UI", 10),
                        text_color=C["text"]).pack(side=tk.LEFT, padx=(16, 0))
        else:
            tk.Checkbutton(interp_row, text="启用插帧", variable=self.enable_interp_var,
                          font=("Microsoft YaHei UI", 10), bg=C["card"], fg=C["text"],
                          selectcolor=C["card"], activebackground=C["card"]).pack(side=tk.LEFT)
            tk.Label(interp_row, text="目标帧率:", font=("Microsoft YaHei UI", 10),
                    bg=C["card"], fg=C["text"]).pack(side=tk.LEFT, padx=(16, 0))

        self.interp_fps_var = tk.StringVar(value="60")
        if HAS_CTK:
            fps_combo = ctk.CTkComboBox(interp_row, variable=self.interp_fps_var,
                                       values=["30", "60", "120", "144"],
                                       font=("Microsoft YaHei UI", 10), width=70,
                                       fg_color=C["input"], text_color=C["text"],
                                       border_color=C["border"], dropdown_fg_color=C["dropdown"],
                                       dropdown_hover_color=C["primary_light"],
                                       corner_radius=4, state="readonly")
            fps_combo.pack(side=tk.LEFT, padx=4)
            ctk.CTkLabel(interp_row, text="fps", font=("Microsoft YaHei UI", 10),
                        text_color=C["text2"]).pack(side=tk.LEFT)
        else:
            fps_combo = ttk.Combobox(interp_row, variable=self.interp_fps_var,
                                    values=["30", "60", "120", "144"],
                                    font=("Microsoft YaHei UI", 10), width=5, state="readonly")
            fps_combo.pack(side=tk.LEFT, padx=4)
            tk.Label(interp_row, text="fps", font=("Microsoft YaHei UI", 10),
                    bg=C["card"], fg=C["text2"]).pack(side=tk.LEFT)

        # 码率设置（同一卡片）
        br_row = tk.Frame(tool_card, bg=C["card"])
        br_row.pack(fill=tk.X, pady=(6, 0))
        self.sr_bitrate_var = tk.StringVar(value="8000")
        if HAS_CTK:
            ctk.CTkLabel(br_row, text="码率:", font=("Microsoft YaHei UI", 10),
                        text_color=C["text"]).pack(side=tk.LEFT)
            ctk.CTkEntry(br_row, textvariable=self.sr_bitrate_var, width=70,
                        font=("Consolas", 10), fg_color=C["input"], text_color=C["text"],
                        border_color=C["border"], corner_radius=4).pack(side=tk.LEFT, padx=4)
            ctk.CTkLabel(br_row, text="kbps", font=("Microsoft YaHei UI", 10),
                        text_color=C["text2"]).pack(side=tk.LEFT)
            for label, val in [("4M", "4000"), ("8M", "8000"), ("12M", "12000"), ("20M", "20000")]:
                ctk.CTkButton(br_row, text=label, width=40, height=24,
                    font=("Microsoft YaHei UI", 9), fg_color=C["input"],
                    hover_color=C["primary_light"], text_color=C["text"],
                    corner_radius=4, command=lambda v=val: self.sr_bitrate_var.set(v)
                ).pack(side=tk.LEFT, padx=2)
        else:
            tk.Label(br_row, text="码率:", font=("Microsoft YaHei UI", 10),
                    bg=C["card"], fg=C["text"]).pack(side=tk.LEFT)
            tk.Entry(br_row, textvariable=self.sr_bitrate_var, width=8,
                    font=("Consolas", 10), bg=C["input"], fg=C["text"]).pack(side=tk.LEFT, padx=4)
            tk.Label(br_row, text="kbps", font=("Microsoft YaHei UI", 10),
                    bg=C["card"], fg=C["text2"]).pack(side=tk.LEFT)
            for label, val in [("4M", "4000"), ("8M", "8000"), ("12M", "12000"), ("20M", "20000")]:
                tk.Button(br_row, text=label, width=4, font=("Microsoft YaHei UI", 9),
                    bg=C["input"], fg=C["text"], activebackground=C["primary_light"],
                    command=lambda v=val: self.sr_bitrate_var.set(v)).pack(side=tk.LEFT, padx=2)

        # 工具说明
        info_card = self._card(self.content, padx=10, pady=8)
        info_text = (
            "AnimeJaNai   TensorRT神经网络，画质最佳，速度~100FPS (推荐)\n"
            "Video2X快    Video2X引擎+libplacebo，23FPS 2x / 6FPS 4x\n"
            "ffmpeg超分   ffmpeg libplacebo + NVENC，~11FPS，兼容性最好"
        )
        if HAS_CTK:
            ctk.CTkLabel(info_card, text="工具对比", font=("Microsoft YaHei UI", 10, "bold"),
                         text_color=C["text"]).pack(anchor="w")
            ctk.CTkLabel(info_card, text=info_text, font=("Consolas", 9),
                         text_color=C["text3"], justify="left").pack(anchor="w", pady=(4, 0))
        else:
            tk.Label(info_card, text="工具对比", font=("Microsoft YaHei UI", 10, "bold"),
                     bg=C["card"], fg=C["text"]).pack(anchor="w")
            tk.Label(info_card, text=info_text, font=("Consolas", 9),
                     bg=C["card"], fg=C["text3"], justify="left").pack(anchor="w", pady=(4, 0))

    # ═══════════════════════════════════════
    #  页面4: 流水线（新增）
    # ═══════════════════════════════════════
    def _build_pipeline_page(self):
        # 使用 _card 辅助方法（Web风格）
        card = self._card(self.content, padx=10, pady=8)

        if HAS_CTK:
            ctk.CTkLabel(card, text="流水线模式 - 多步骤自动串联", font=("Microsoft YaHei UI", 11, "bold"),
                         text_color=C["text"]).pack(anchor="w")
            ctk.CTkLabel(card, text="勾选需要的步骤，视频会按顺序自动处理",
                         font=("Consolas", 9), text_color=C["text2"]).pack(anchor="w", pady=(2, 8))
        else:
            tk.Label(card, text="🔗 流水线模式 — 多步骤自动串联", font=("Microsoft YaHei UI", 11, "bold"),
                     bg=C["card"], fg=C["text"]).pack(anchor="w")
            tk.Label(card, text="勾选需要的步骤，视频会按顺序自动处理",
                     font=("Consolas", 9), bg=C["card"], fg=C["text2"]).pack(anchor="w", pady=(2, 8))

        # 步骤列表（可拖动排序）
        if not hasattr(self, 'pipe_steps'):
            self.pipe_steps = [
                {"id": "rotate", "name": "横转竖", "icon": "🔄", "var": tk.BooleanVar(value=False)},
                {"id": "frame", "name": "视频套框", "icon": "🖼", "var": tk.BooleanVar(value=False)},
                {"id": "pip", "name": "画中画", "icon": "📺", "var": tk.BooleanVar(value=False)},
                {"id": "sr", "name": "超分辨率", "icon": "🔍", "var": tk.BooleanVar(value=False)},
                {"id": "split", "name": "视频分割", "icon": "✂", "var": tk.BooleanVar(value=False)},
                {"id": "merge", "name": "视频合并", "icon": "🔗", "var": tk.BooleanVar(value=False)},
                {"id": "intro", "name": "片头片尾", "icon": "🎬", "var": tk.BooleanVar(value=False)},
                {"id": "fix", "name": "帧修复", "icon": "🔧", "var": tk.BooleanVar(value=False)},
            ]

        step_frame = tk.Frame(card, bg=C["card"])
        step_frame.pack(fill=tk.X, pady=4)

        # 提示文字
        tk.Label(step_frame, text="勾选步骤，拖动调整顺序：", font=("Microsoft YaHei UI", 9),
                 bg=C["card"], fg=C["text2"]).pack(anchor="w", pady=(0, 4))

        # 可拖动列表
        self.pipe_listbox = tk.Listbox(step_frame, height=7, font=("Microsoft YaHei UI", 10),
                                        bg=C["input"], fg=C["text"], selectbackground=C["primary"],
                                        selectforeground="white", relief="flat", borderwidth=0,
                                        highlightthickness=0)
        self.pipe_listbox.pack(fill=tk.X, pady=(0, 4))

        # 填充列表
        for step in self.pipe_steps:
            status = "✓" if step["var"].get() else "○"
            self.pipe_listbox.insert(tk.END, f"  {status} {step['icon']} {step['name']}")

        # 拖拽功能（长按触发）
        self._pipe_drag_data = {"item": None, "index": None, "press_time": 0, "dragging": False}
        def _pipe_on_press(event):
            sel = self.pipe_listbox.nearest(event.y)
            if sel >= 0:
                self._pipe_drag_data["index"] = sel
                self._pipe_drag_data["item"] = self.pipe_steps[sel]
                self._pipe_drag_data["press_time"] = time.time()
                self._pipe_drag_data["dragging"] = False
        def _pipe_on_motion(event):
            # 长按超过300ms才开始拖动
            if self._pipe_drag_data["index"] is None:
                return
            if not self._pipe_drag_data["dragging"]:
                if time.time() - self._pipe_drag_data["press_time"] < 0.3:
                    return
                self._pipe_drag_data["dragging"] = True
            new_index = self.pipe_listbox.nearest(event.y)
            if new_index >= 0 and new_index != self._pipe_drag_data["index"]:
                old_idx = self._pipe_drag_data["index"]
                self.pipe_steps[old_idx], self.pipe_steps[new_index] = self.pipe_steps[new_index], self.pipe_steps[old_idx]
                self._pipe_drag_data["index"] = new_index
                self._refresh_pipe_listbox()
        def _pipe_on_release(event):
            self._pipe_drag_data = {"item": None, "index": None, "press_time": 0, "dragging": False}

        self.pipe_listbox.bind("<Button-1>", _pipe_on_press)
        self.pipe_listbox.bind("<B1-Motion>", _pipe_on_motion)
        self.pipe_listbox.bind("<ButtonRelease-1>", _pipe_on_release)

        # 双击切换勾选状态
        def _pipe_toggle(event):
            sel = self.pipe_listbox.nearest(event.y)
            if sel >= 0:
                step = self.pipe_steps[sel]
                step["var"].set(not step["var"].get())
                self._refresh_pipe_listbox()
        self.pipe_listbox.bind("<Double-Button-1>", _pipe_toggle)

        # 按钮行
        btn_row = tk.Frame(step_frame, bg=C["card"])
        btn_row.pack(fill=tk.X, pady=(4, 0))
        tk.Button(btn_row, text="全选", font=("Microsoft YaHei UI", 9),
                  bg=C["btn"], fg=C["text1"], relief="flat", padx=8, pady=2,
                  command=lambda: self._pipe_select_all(True)).pack(side=tk.LEFT, padx=(0, 4))
        tk.Button(btn_row, text="全不选", font=("Microsoft YaHei UI", 9),
                  bg=C["btn"], fg=C["text1"], relief="flat", padx=8, pady=2,
                  command=lambda: self._pipe_select_all(False)).pack(side=tk.LEFT, padx=(0, 4))
        tk.Button(btn_row, text="上移", font=("Microsoft YaHei UI", 9),
                  bg=C["btn"], fg=C["text1"], relief="flat", padx=8, pady=2,
                  command=self._pipe_move_up).pack(side=tk.LEFT, padx=(0, 4))
        tk.Button(btn_row, text="下移", font=("Microsoft YaHei UI", 9),
                  bg=C["btn"], fg=C["text1"], relief="flat", padx=8, pady=2,
                  command=self._pipe_move_down).pack(side=tk.LEFT)

        # 提示
        tk.Label(card, text="先在各模式页面设置好模板和区域，再回到流水线页面勾选步骤",
                 font=("Microsoft YaHei UI", 9), bg=C["card"], fg=C["text3"]).pack(anchor="w", pady=(4, 0))

    def _refresh_pipe_listbox(self):
        """刷新流水线步骤列表显示"""
        if not hasattr(self, 'pipe_listbox') or not hasattr(self, 'pipe_steps'):
            return
        self.pipe_listbox.delete(0, tk.END)
        for i, step in enumerate(self.pipe_steps):
            status = "✓" if step["var"].get() else "○"
            self.pipe_listbox.insert(tk.END, f"  {status} {step['icon']} {step['name']}")
            # 已启用的步骤用不同颜色
            if step["var"].get():
                self.pipe_listbox.itemconfigure(i, fg=C["primary"])

    def _pipe_select_all(self, select):
        """全选/全不选流水线步骤"""
        if not hasattr(self, 'pipe_steps'):
            return
        for step in self.pipe_steps:
            step["var"].set(select)
        self._refresh_pipe_listbox()

    def _pipe_move_up(self):
        """上移选中的流水线步骤"""
        if not hasattr(self, 'pipe_listbox') or not hasattr(self, 'pipe_steps'):
            return
        sel = self.pipe_listbox.curselection()
        if not sel or sel[0] == 0:
            return
        idx = sel[0]
        self.pipe_steps[idx], self.pipe_steps[idx-1] = self.pipe_steps[idx-1], self.pipe_steps[idx]
        self._refresh_pipe_listbox()
        self.pipe_listbox.selection_set(idx-1)

    def _pipe_move_down(self):
        """下移选中的流水线步骤"""
        if not hasattr(self, 'pipe_listbox') or not hasattr(self, 'pipe_steps'):
            return
        sel = self.pipe_listbox.curselection()
        if not sel or sel[0] >= len(self.pipe_steps) - 1:
            return
        idx = sel[0]
        self.pipe_steps[idx], self.pipe_steps[idx+1] = self.pipe_steps[idx+1], self.pipe_steps[idx]
        self._refresh_pipe_listbox()
        self.pipe_listbox.selection_set(idx+1)

    # ═══════════════════════════════════════
    #  页面5: 分割
    # ═══════════════════════════════════════
    def _build_split_page(self):
        card = self._card(self.content, padx=10, pady=8)
        if HAS_CTK:
            ctk.CTkLabel(card, text="视频分割", font=("Microsoft YaHei UI", 11, "bold"),
                        text_color=C["text"]).pack(anchor="w")
            ctk.CTkLabel(card, text="将视频按指定方式分割为多个文件",
                        font=("Consolas", 9), text_color=C["text2"]).pack(anchor="w", pady=(2, 8))
        else:
            tk.Label(card, text="✂ 视频分割", font=("Microsoft YaHei UI", 11, "bold"),
                    bg=C["card"], fg=C["text"]).pack(anchor="w")
            tk.Label(card, text="将视频按指定方式分割为多个文件",
                    font=("Consolas", 9), bg=C["card"], fg=C["text2"]).pack(anchor="w", pady=(2, 8))

        # 分割方式
        mode_frame = tk.Frame(card, bg=C["card"])
        mode_frame.pack(fill=tk.X, pady=4)
        for txt, val in [("按时长", "time"), ("按大小", "size"), ("按段数", "segments")]:
            tk.Radiobutton(mode_frame, text=txt, variable=self.split_mode, value=val,
                          font=("Microsoft YaHei UI", 10), bg=C["card"], fg=C["text1"],
                          selectcolor=C["card"], activebackground=C["card"]).pack(side=tk.LEFT, padx=8)

        # 参数输入
        param_frame = tk.Frame(card, bg=C["card"])
        param_frame.pack(fill=tk.X, pady=4)
        # 时长
        tk.Label(param_frame, text="时长(秒):", font=("Microsoft YaHei UI", 9),
                bg=C["card"], fg=C["text2"]).grid(row=0, column=0, sticky="w", padx=4)
        tk.Entry(param_frame, textvariable=self.split_duration, font=("Consolas", 10),
                width=8, bg=C["input"], fg=C["text"]).grid(row=0, column=1, padx=4)
        # 大小
        tk.Label(param_frame, text="大小(MB):", font=("Microsoft YaHei UI", 9),
                bg=C["card"], fg=C["text2"]).grid(row=0, column=2, sticky="w", padx=4)
        tk.Entry(param_frame, textvariable=self.split_size, font=("Consolas", 10),
                width=8, bg=C["input"], fg=C["text"]).grid(row=0, column=3, padx=4)
        # 段数
        tk.Label(param_frame, text="段数:", font=("Microsoft YaHei UI", 9),
                bg=C["card"], fg=C["text2"]).grid(row=0, column=4, sticky="w", padx=4)
        tk.Entry(param_frame, textvariable=self.split_segments, font=("Consolas", 10),
                width=8, bg=C["input"], fg=C["text"]).grid(row=0, column=5, padx=4)

        tk.Label(card, text="💡 按时长: 每段N秒 | 按大小: 每段N MB | 按段数: 平均分成N段",
                font=("Microsoft YaHei UI", 9), bg=C["card"], fg=C["text3"]).pack(anchor="w", pady=(8, 0))

    # ═══════════════════════════════════════
    #  页面6: 合并
    # ═══════════════════════════════════════
    def _build_merge_page(self):
        card = self._card(self.content, padx=10, pady=8)
        if HAS_CTK:
            ctk.CTkLabel(card, text="视频合并", font=("Microsoft YaHei UI", 11, "bold"),
                        text_color=C["text"]).pack(anchor="w")
            ctk.CTkLabel(card, text="将多个视频文件合并为一个",
                        font=("Consolas", 9), text_color=C["text2"]).pack(anchor="w", pady=(2, 8))
        else:
            tk.Label(card, text="🔗 视频合并", font=("Microsoft YaHei UI", 11, "bold"),
                    bg=C["card"], fg=C["text"]).pack(anchor="w")
            tk.Label(card, text="将多个视频文件合并为一个",
                    font=("Consolas", 9), bg=C["card"], fg=C["text2"]).pack(anchor="w", pady=(2, 8))

        tk.Label(card, text="💡 流拷贝模式（快速，不重编码）| 按添加顺序合并 | 支持文件夹导入",
                font=("Microsoft YaHei UI", 9), bg=C["card"], fg=C["text3"]).pack(anchor="w", pady=(8, 0))

    # ═══════════════════════════════════════
    #  页面7: 片头片尾
    # ═══════════════════════════════════════
    def _build_intro_outro_page(self):
        card = self._card(self.content, padx=10, pady=8)
        if HAS_CTK:
            ctk.CTkLabel(card, text="添加片头片尾", font=("Microsoft YaHei UI", 11, "bold"),
                        text_color=C["text"]).pack(anchor="w")
            ctk.CTkLabel(card, text="为视频批量添加片头和/或片尾",
                        font=("Consolas", 9), text_color=C["text2"]).pack(anchor="w", pady=(2, 8))
        else:
            tk.Label(card, text="🎬 添加片头片尾", font=("Microsoft YaHei UI", 11, "bold"),
                    bg=C["card"], fg=C["text"]).pack(anchor="w")
            tk.Label(card, text="为视频批量添加片头和/或片尾",
                    font=("Consolas", 9), bg=C["card"], fg=C["text2"]).pack(anchor="w", pady=(2, 8))

        # 片头
        io_frame = tk.Frame(card, bg=C["card"])
        io_frame.pack(fill=tk.X, pady=4)
        tk.Label(io_frame, text="片头:", font=("Microsoft YaHei UI", 10),
                bg=C["card"], fg=C["text"]).pack(side=tk.LEFT)
        self.intro_label = tk.Label(io_frame, text="未选择", font=("Consolas", 9),
                                    bg=C["card"], fg=C["text3"])
        self.intro_label.pack(side=tk.LEFT, padx=8)
        self._btn(io_frame, "选择", self._select_intro, width=5).pack(side=tk.LEFT, padx=2)
        self._btn(io_frame, "清除", lambda: self._clear_intro_outro("intro"), width=5).pack(side=tk.LEFT, padx=2)

        # 片尾
        io_frame2 = tk.Frame(card, bg=C["card"])
        io_frame2.pack(fill=tk.X, pady=4)
        tk.Label(io_frame2, text="片尾:", font=("Microsoft YaHei UI", 10),
                bg=C["card"], fg=C["text"]).pack(side=tk.LEFT)
        self.outro_label = tk.Label(io_frame2, text="未选择", font=("Consolas", 9),
                                    bg=C["card"], fg=C["text3"])
        self.outro_label.pack(side=tk.LEFT, padx=8)
        self._btn(io_frame2, "选择", self._select_outro, width=5).pack(side=tk.LEFT, padx=2)
        self._btn(io_frame2, "清除", lambda: self._clear_intro_outro("outro"), width=5).pack(side=tk.LEFT, padx=2)

        # 恢复已选
        if self.intro_video and os.path.exists(self.intro_video):
            self._configure_label(self.intro_label, text=os.path.basename(self.intro_video), fg=C["text"])
        if self.outro_video and os.path.exists(self.outro_video):
            self._configure_label(self.outro_label, text=os.path.basename(self.outro_video), fg=C["text"])

        tk.Label(card, text="💡 片头片尾会自动重编码匹配正片格式 | 重编码结果会缓存",
                font=("Microsoft YaHei UI", 9), bg=C["card"], fg=C["text3"]).pack(anchor="w", pady=(8, 0))

    # ═══════════════════════════════════════
    #  帧损坏修复页面
    # ═══════════════════════════════════════
    def _build_fix_frame_page(self):
        card = self._card(self.content, padx=10, pady=8)
        if HAS_CTK:
            ctk.CTkLabel(card, text="帧损坏修复", font=("Microsoft YaHei UI", 11, "bold"),
                        text_color=C["text"]).pack(anchor="w")
            ctk.CTkLabel(card, text="修复片头片尾画面不显示、时长异常等问题",
                        font=("Consolas", 9), text_color=C["text2"]).pack(anchor="w", pady=(2, 8))
        else:
            tk.Label(card, text="🎬 帧损坏修复", font=("Microsoft YaHei UI", 11, "bold"),
                    bg=C["card"], fg=C["text"]).pack(anchor="w")
            tk.Label(card, text="修复片头片尾画面不显示、时长异常等问题",
                    font=("Consolas", 9), bg=C["card"], fg=C["text2"]).pack(anchor="w", pady=(2, 8))

        # 说明
        info_text = (
            "适用场景:\n"
            "  • 片头/片尾添加后画面不显示（黑屏）\n"
            "  • 视频时长异常膨胀（如30分钟变成100分钟）\n"
            "  • 片头片尾与正片帧率/timebase不匹配\n\n"
            "修复原理:\n"
            "  1. 检测正片的帧率、timebase、编码格式\n"
            "  2. 重编码片头片尾完全匹配正片参数\n"
            "  3. 用concat demuxer重新拼接\n\n"
            "使用方法:\n"
            "  1. 先在「片头片尾」模式中设置片头/片尾\n"
            "  2. 导入需要修复的视频\n"
            "  3. 点击下方「开始修复」按钮"
        )
        tk.Label(card, text=info_text, font=("Consolas", 9),
                bg=C["card"], fg=C["text2"], justify=tk.LEFT).pack(anchor="w", pady=(0, 10))

        # 修复按钮
        btn_row = tk.Frame(card, bg=C["card"])
        btn_row.pack(fill=tk.X, pady=4)
        self._btn(btn_row, "开始修复", self._fix_frame_corruption_batch, width=12).pack(side=tk.LEFT, padx=4)
        self._btn(btn_row, "清除缓存", self._clear_intro_outro_cache, width=10).pack(side=tk.LEFT, padx=4)

        tk.Label(card, text="💡 修复后会替换原文件 | 片头片尾重编码结果会缓存",
                font=("Microsoft YaHei UI", 9), bg=C["card"], fg=C["text3"]).pack(anchor="w", pady=(8, 0))

    def _fix_frame_corruption_batch(self):
        """批量帧损坏修复"""
        if not self.videos:
            self._log("❌ 请先导入视频")
            return
        if not self.intro_video and not self.outro_video:
            self._log("❌ 请先在「片头片尾」模式中设置片头/片尾")
            return
        threading.Thread(target=self._fix_frame_corruption_batch_thread, daemon=True).start()

    def _fix_frame_corruption_batch_thread(self):
        """批量帧损坏修复线程"""
        total = len(self.videos)
        self._log(f"\n🎬 开始批量帧修复 ({total}个视频)")
        success = 0
        for i, vpath in enumerate(self.videos):
            if self._cancel:
                break
            if not os.path.exists(vpath):
                self._log(f"  ❌ 文件不存在: {os.path.basename(vpath)}")
                continue
            self._log(f"\n[{i+1}/{total}] {os.path.basename(vpath)}")
            self._set_status(f"🎬 帧修复 {i+1}/{total}")
            try:
                self._fix_frame_corruption_thread(vpath)
                success += 1
            except Exception as e:
                self._log(f"  ❌ 修复失败: {e}")
        self._log(f"\n✅ 帧修复完成! {success}/{total} 成功")
        self._set_status("✅ 帧修复完成")

    def _clear_intro_outro_cache(self):
        """清除片头片尾缓存"""
        cache_dir = os.path.join(os.path.dirname(os.path.abspath(__file__)), ".intro_outro_cache")
        if os.path.exists(cache_dir):
            import shutil
            shutil.rmtree(cache_dir)
            self._log("🗑 片头片尾缓存已清除")
        else:
            self._log("💡 没有缓存需要清除")

    # ═══════════════════════════════════════
    #  处理函数: 分割
    # ═══════════════════════════════════════
    def _process_split(self, out):
        """视频分割处理"""
        mode = self.split_mode.get()
        codec = self.codec_var.get()

        # 构建任务列表: [(output_dir, video_list, group_name)]
        tasks = []
        if self.folder_groups:
            for g in self.folder_groups:
                gout = os.path.join(out, g["name"])
                os.makedirs(gout, exist_ok=True)
                tasks.append((gout, g["videos"], g["name"]))
        else:
            os.makedirs(out, exist_ok=True)
            tasks.append((out, self.videos, None))

        done = 0
        total = sum(len(t[1]) for t in tasks)

        for task_out, vids, gname in tasks:
            for vpath in vids:
                if self._cancel: break
                done += 1
                name = os.path.splitext(os.path.basename(vpath))[0]
                self._set_status(f"✂ 分割 {done}/{total}: {name}")
                self._update_progress(done / total * 100)

                try:
                    info = self._get_video_info(vpath)
                    duration = info.get("duration", 0)
                    if duration <= 0:
                        self._log(f"  ❌ 无法获取时长: {name}")
                        continue

                    if mode == "time":
                        seg_dur = float(self.split_duration.get())
                        segments = []
                        t = 0
                        while t < duration:
                            segments.append((t, min(seg_dur, duration - t)))
                            t += seg_dur
                    elif mode == "size":
                        target_mb = float(self.split_size.get())
                        src_br = info.get("bitrate", 5000)
                        seg_dur = target_mb * 8 * 1024 / max(src_br, 1)
                        segments = []
                        t = 0
                        while t < duration:
                            segments.append((t, min(seg_dur, duration - t)))
                            t += seg_dur
                    else:  # segments
                        n = max(1, int(self.split_segments.get()))
                        seg_dur = duration / n
                        segments = [(i * seg_dur, seg_dur) for i in range(n)]

                    for si, (start, dur) in enumerate(segments):
                        if self._cancel: break
                        seg_name = f"{name}_part{si+1:03d}.mp4"
                        seg_path = os.path.join(task_out, seg_name)
                        self._log(f"  ✂ {seg_name} ({start:.0f}s-{start+dur:.0f}s)")

                        target_br = self._get_target_bitrate(vpath)
                        cmd = [self.ffmpeg, '-y', '-ss', str(start), '-i', vpath,
                               '-t', str(dur), '-c', 'copy',
                               '-avoid_negative_ts', 'make_zero',
                               '-movflags', '+faststart', seg_path]
                        r = subprocess.run(cmd, capture_output=True, timeout=300)
                        if r.returncode != 0:
                            # fallback to re-encode
                            cmd2 = [self.ffmpeg, '-y', '-hwaccel', 'cuda', '-ss', str(start), '-i', vpath,
                                    '-t', str(dur)] + self._encode_args(codec, target_br) + [
                                    '-avoid_negative_ts', 'make_zero',
                                    '-movflags', '+faststart', seg_path]
                            r = subprocess.run(cmd2, capture_output=True, timeout=600)
                        if r.returncode == 0:
                            if hasattr(self, "_flac24_files"): self._flac24_files.append(seg_path)
                            self._log(f"    ✅ 完成: {seg_name}")
                        else:
                            self._log(f"    ❌ 失败: {seg_name}")

                    self._mark_processed(vpath)
                except Exception as e:
                    self._log(f"  ❌ 异常: {e}")

        self._log(f"✂ 分割完成!")

    # ═══════════════════════════════════════
    #  处理函数: 合并
    # ═══════════════════════════════════════
    def _get_video_timebase(self, filepath):
        """获取视频流的timebase"""
        try:
            ffprobe = self.ffmpeg.replace("ffmpeg", "ffprobe") if "ffmpeg" in self.ffmpeg else "ffprobe"
            r = subprocess.run([ffprobe, '-v', 'quiet', '-select_streams', 'v:0',
                               '-show_entries', 'stream=time_base', '-print_format', 'json', filepath],
                              capture_output=True, text=True, timeout=30)
            import json
            d = json.loads(r.stdout)
            return d['streams'][0].get('time_base', '1/24000')
        except:
            return '1/24000'

    def _process_merge(self, out):
        """视频合并处理（统一timebase + 流拷贝）"""
        import tempfile
        import shutil

        # 构建任务列表
        tasks = []
        if self.folder_groups:
            for g in self.folder_groups:
                gout = os.path.join(out, g["name"])
                os.makedirs(gout, exist_ok=True)
                tasks.append((gout, g["videos"], g["name"]))
        else:
            os.makedirs(out, exist_ok=True)
            tasks.append((out, self.videos, None))

        done = 0
        total = len(tasks)

        for task_out, vids, gname in tasks:
            if self._cancel: break
            done += 1
            self._set_status(f"🔗 合并 {done}/{total}")
            self._update_progress(done / total * 100)

            if len(vids) < 1:
                self._log(f"  ⚠️ 无视频可合并")
                continue

            merge_name = f"{gname}{self._get_output_ext()}" if gname else f"merged{self._get_output_ext()}"
            merge_path = os.path.join(task_out, merge_name)

            # 检测格式和timebase
            fmts = set(os.path.splitext(v)[1].lower() for v in vids)
            needs_remux = len(fmts) > 1 or '.ts' in fmts or '.flv' in fmts or '.mkv' in fmts

            # 获取第一个视频的timebase作为基准
            ref_tb = self._get_video_timebase(vids[0])
            self._log(f"  📊 基准timebase: {ref_tb} (来自 {os.path.basename(vids[0])})")

            # 所有视频统一转封装为MP4（统一timebase）
            remux_dir = tempfile.mkdtemp(prefix='vpt_remux_')
            unified_files = []
            total_vids = len(vids)
            for i, v in enumerate(vids):
                if self._cancel: break
                # 更新进度：转封装阶段
                vid_progress = (i + 1) / total_vids * 100
                self._set_status(f"🔗 合并 {done}/{total} - 转封装 {i+1}/{total_vids}")
                self._update_progress(vid_progress)
                self.root.update_idletasks()

                ext = os.path.splitext(v)[1].lower()
                # 检查当前文件的timebase
                cur_tb = self._get_video_timebase(v)
                if ext != '.mp4' or cur_tb != ref_tb:
                    # 需要转封装（非MP4 或 timebase不匹配）
                    remux_path = os.path.join(remux_dir, f"part_{i:04d}.mp4")
                    cmd = [self.ffmpeg, '-y', '-i', v,
                           '-c', 'copy', '-bsf:a', 'aac_adtstoasc',
                           '-video_track_timescale', ref_tb.replace('1/', ''),
                           remux_path]
                    r = subprocess.run(cmd, capture_output=True, timeout=600)
                    if r.returncode == 0:
                        unified_files.append(remux_path)
                        tag = "格式" if ext != '.mp4' else "timebase"
                        self._log(f"    ✅ [{i+1}/{total_vids}] {os.path.basename(v)} → MP4 (修复{tag})")
                    else:
                        self._log(f"    ⚠️ [{i+1}/{total_vids}] 转封装失败: {os.path.basename(v)}，跳过")
                else:
                    unified_files.append(v)
                    self._log(f"    ✅ [{i+1}/{total_vids}] {os.path.basename(v)} → 无需转封装")

            if len(unified_files) < 2:
                self._log(f"  ⚠️ 可用视频不足，跳过合并")
                shutil.rmtree(remux_dir, ignore_errors=True)
                continue

            # 创建concat列表
            list_file = os.path.join(remux_dir, "concat.txt")
            with open(list_file, "w", encoding="utf-8") as f:
                for v in unified_files:
                    f.write(f"file '{v.replace(chr(92), '/')}'" + "\n")

            # 合并
            self._log(f"  🔗 合并 {len(unified_files)} 个视频 → {merge_name}")
            cmd = [self.ffmpeg, '-y', '-fflags', '+discardcorrupt',
                   '-f', 'concat', '-safe', '0', '-i', list_file,
                   '-c', 'copy', '-movflags', '+faststart', merge_path]
            r = subprocess.run(cmd, capture_output=True, timeout=3600)

            if r.returncode == 0:
                # 验证合并结果：视频和音频时长是否一致（合并为一次 ffprobe 调用）
                try:
                    probe = subprocess.run([self.ffprobe, '-v', 'quiet', '-select_streams', 'v:0:a:0',
                                           '-show_entries', 'stream=duration,codec_type', '-print_format', 'json', merge_path],
                                          capture_output=True, text=True, timeout=30)
                    import json
                    probe_data = json.loads(probe.stdout)
                    vd = ad = 0
                    for s in probe_data.get('streams', []):
                        dur = float(s.get('duration', 0))
                        if s.get('codec_type') == 'video':
                            vd = dur
                        elif s.get('codec_type') == 'audio':
                            ad = dur
                    diff = abs(vd - ad) / max(vd, ad) * 100 if max(vd, ad) > 0 else 0
                    if diff > 5:
                        self._log(f"  ⚠️ 视频/音频时长差异 {diff:.1f}%，尝试重编码修复...")
                        # 重编码修复
                        fix_path = merge_path + '.fix.mp4'
                        cmd_fix = [self.ffmpeg, '-y', '-hwaccel', 'cuda', '-i', merge_path,
                                   '-c:v', 'hevc_nvenc', '-preset', 'p1', '-rc', 'vbr', '-b:v', '6000k',
                                   *self._get_audio_args(), '-movflags', '+faststart', fix_path]
                        r2 = subprocess.run(cmd_fix, capture_output=True, timeout=7200)
                        if r2.returncode == 0:
                            os.replace(fix_path, merge_path)
                            self._log(f"  ✅ 重编码修复成功")
                        else:
                            self._log(f"  ⚠️ 重编码修复失败，保留原文件")
                except:
                    pass
                if hasattr(self, "_flac24_files"): self._flac24_files.append(merge_path)
                self._log(f"  ✅ 合并完成: {merge_name}")
                for v in vids:
                    self._mark_processed(v)
            else:
                err = r.stderr.decode('utf-8', errors='ignore')[-500:] if r.stderr else "无错误信息"
                self._log(f"  ❌ 合并失败: {merge_name}\n{err}")

            shutil.rmtree(remux_dir, ignore_errors=True)

        self._log(f"🔗 合并完成!")

    # ═══════════════════════════════════════
    #  处理函数: 片头片尾
    # ═══════════════════════════════════════
    def _process_intro_outro_mode(self, out):
        """独立片头片尾处理模式"""
        if not self.intro_video and not self.outro_video:
            self._log("❌ 未设置片头或片尾")
            return

        # 构建任务列表
        tasks = []
        if self.folder_groups:
            for g in self.folder_groups:
                gout = os.path.join(out, g["name"])
                os.makedirs(gout, exist_ok=True)
                tasks.append((gout, g["videos"], g["name"]))
        else:
            os.makedirs(out, exist_ok=True)
            tasks.append((out, self.videos, None))

        done = 0
        total = sum(len(t[1]) for t in tasks)

        for task_out, vids, gname in tasks:
            for vpath in vids:
                if self._cancel: break
                done += 1
                name = os.path.splitext(os.path.basename(vpath))[0]
                self._set_status(f"🎬 片头片尾 {done}/{total}: {name}")
                self._update_progress(done / total * 100)

                try:
                    import shutil
                    out_name = f"{name}{self._get_output_ext()}"
                    outpath = os.path.join(task_out, out_name)
                    shutil.copy2(vpath, outpath)
                    self._append_intro_outro(outpath)
                    self._mark_processed(vpath)
                    if hasattr(self, "_flac24_files"): self._flac24_files.append(outpath)
                    self._log(f"  ✅ 完成: {out_name}")
                except Exception as e:
                    self._log(f"  ❌ 异常: {e}")

        self._log(f"🎬 片头片尾处理完成!")

    # ═══════════════════════════════════════
    #  处理控制（带动画）
    # ═══════════════════════════════════════

    def _on_start_click(self):
        """开始按钮点击 — 带闪光动效"""
        if HAS_CTK:
            self._animate_button_click(self.btn_start, C["success"], "#88ffdd")
            # 脉冲效果
            self._animate_pulse(self.btn_start, C["success"], "#66ffcc", 4)
        self._start()

    def _on_stop_click(self):
        """停止按钮点击 — 带闪光动效"""
        if HAS_CTK:
            self._animate_button_click(self.btn_stop, C["danger"], "#ff9999")
        self._stop()

    def _start(self):
        if self._processing: return
        mode = self.mode_var.get()

        # 检查视频列表
        has_videos = len(self.videos) > 0 or len(self.folder_groups) > 0
        if not has_videos:
            messagebox.showwarning("提示", "请添加视频文件或文件夹"); return

        if mode == "套框":
            if not self.frame_template:
                messagebox.showwarning("提示", "请选择模板图片"); return
            if not self.frame_roi:
                messagebox.showwarning("提示", "请框选视频区域"); return
            info = f"模板: {os.path.basename(self.frame_template)}\n区域: {self.frame_roi}"
        elif mode == "画中画":
            if not self.pip_template:
                messagebox.showwarning("提示", "请选择模板图片"); return
            if not self.pip_regions:
                messagebox.showwarning("提示", "请至少框选一个区域"); return
            info = f"模板: {os.path.basename(self.pip_template)}\n区域: {len(self.pip_regions)}个"
        elif mode == "横转竖":
            info = f"方向: {'顺时针' if self.rotate_dir.get()=='cw' else '逆时针'}90°"
        elif mode == "超分":
            tool = self.sr_tool_var.get()
            scale = self.sr_scale_var.get()
            tool_names = {"realesrgan": "Real-ESRGAN", "waifu2x": "waifu2x", "video2x": "Video2X", "mpv_sr": "mpv超分"}
            info = f"工具: {tool_names.get(tool, tool)}\n倍率: {scale}x"
        elif mode == "分割":
            info = f"分割方式: {self.split_mode.get()}"
        elif mode == "合并":
            info = "合并视频"
        elif mode == "片头片尾":
            if not self.intro_video and not self.outro_video:
                messagebox.showwarning("提示", "请设置片头或片尾"); return
            info = f"片头: {'有' if self.intro_video else '无'}, 片尾: {'有' if self.outro_video else '无'}"
        elif mode == "流水线":
            steps = []
            if hasattr(self, 'pipe_steps'):
                for step in self.pipe_steps:
                    if step["var"].get():
                        steps.append(step["name"])
            else:
                # 兼容旧版本
                if hasattr(self, 'pipe_rotate_var') and self.pipe_rotate_var.get(): steps.append("横转竖")
                if hasattr(self, 'pipe_frame_var') and self.pipe_frame_var.get(): steps.append("套框")
                if hasattr(self, 'pipe_pip_var') and self.pipe_pip_var.get(): steps.append("画中画")
                if hasattr(self, 'pipe_split_var') and self.pipe_split_var.get(): steps.append("分割")
                if hasattr(self, 'pipe_merge_var') and self.pipe_merge_var.get(): steps.append("合并")
                if hasattr(self, 'pipe_intro_var') and self.pipe_intro_var.get(): steps.append("片头片尾")
                if hasattr(self, 'pipe_fix_var') and self.pipe_fix_var.get(): steps.append("帧修复")
            if not steps:
                messagebox.showwarning("提示", "请至少勾选一个步骤"); return
            info = f"步骤: {' → '.join(steps)}"
        else:
            return

        file_info = ""
        if self.folder_groups:
            total_vids = sum(len(g["videos"]) for g in self.folder_groups)
            file_info = f"\n文件夹: {len(self.folder_groups)}个 ({total_vids}个视频)"
        else:
            file_info = f"\n视频: {len(self.videos)}个"

        if self.merge_var.get():
            if self.merge_mode.get() == "folder":
                merge_info = "\n合并: 单个文件夹合并"
            else:
                merge_info = f"\n合并: 每{self.merge_count.get()}个合并"
        else:
            merge_info = ""
        if self.bitrate_mode.get() == "percent":
            codec_info = f"编码: {self.codec_var.get()} 源码率{self.bitrate_percent.get()}%"
        else:
            codec_info = f"编码: {self.codec_var.get()} {self.bitrate_var.get()}kbps"

        if not messagebox.askyesno("确认处理",
            f"模式: {mode}\n{info}\n{codec_info}{merge_info}{file_info}\n\n输出: {self.out_dir.get()}\n\n开始处理？"):
            return

        self._processing = True
        self._cancel = False
        self.btn_start.configure(state="disabled")
        self.btn_stop.configure(state="normal")
        self.progress["value"] = 0
        self.lbl_eta.configure(text="🔄 启动中...")
        self._log(f"🚀 准备处理 [{mode}]...")

        # 启动旋转加载动画
        if hasattr(self, 'header_spinner'):
            self._spinner_active = True

        threading.Thread(target=self._process_worker, daemon=True).start()

    def _stop(self):
        self._cancel = True
        self._log("⏹ 正在停止...")
        if self._current_proc:
            try:
                import signal
                self._current_proc.send_signal(signal.CTRL_C_EVENT)
                self._log("⏹ 已发送停止信号")
            except:
                try:
                    self._current_proc.kill()
                    self._log("⏹ 已强制终止ffmpeg进程")
                except:
                    pass
        self.btn_stop.configure(state="disabled")
        self.btn_start.configure(state="normal")
        # 清理所有动画状态
        self._spinner_active = False
        if hasattr(self, '_loading_active'):
            self._loading_active = False
        self._stop_loading(self.lbl_status, "⏹ 已停止")
        self._processing = False
        self._log("⏹ 已停止")

    def _process_worker(self):
        mode = self.mode_var.get()
        out = self.out_dir.get()
        os.makedirs(out, exist_ok=True)
        t0 = time.time()

        self._log(f"🚀 开始处理 [{mode}]")
        self._flac24_files = []  # 跟踪本次处理的输出文件

        try:
            if mode == "分割":
                self._process_split(out)
            elif mode == "合并":
                self._process_merge(out)
            elif mode == "片头片尾":
                self._process_intro_outro_mode(out)
            elif mode == "套框":
                self._process_with_folder_groups(self._process_frame_single, "_套框", out)
            elif mode == "画中画":
                self._process_with_folder_groups(self._process_pip_single_wrapper, "_画中画", out)
            elif mode == "横转竖":
                self._process_with_folder_groups(self._process_rotate_single, "_竖屏", out)
            elif mode == "超分":
                sr_tool = self.sr_tool_var.get()
                sr_scale = self.sr_scale_var.get()
                suffix = f"_{sr_tool}_x{sr_scale}"
                self._process_with_folder_groups(self._process_sr_single, suffix, out)
            elif mode == "流水线":
                self._process_pipeline(out)
        except Exception as e:
            import traceback
            self._log(f"❌ 错误: {e}")
            self._log(traceback.format_exc()[-300:])

        # 24-bit FLAC后处理（仅B站预设，只处理本次输出的文件）
        if self._needs_flac24() and hasattr(self, '_flac24_files') and self._flac24_files:
            self._post_flac24_dir(out, self._flac24_files)

        elapsed = time.time() - t0
        self._processing = False
        try:
            def _finish():
                self.btn_start.configure(state="normal")
                self.btn_stop.configure(state="disabled")
                # 停止旋转动画
                if hasattr(self, 'header_spinner'):
                    self._spinner_active = False
                # 完成脉冲动效
                if HAS_CTK:
                    self._animate_pulse(self.btn_start, C["success"], "#44ffcc", 3)
                self.progress["value"] = 100
                self.lbl_eta.configure(text=f"✅ 共 {elapsed:.1f}s")
                self._stop_loading(self.lbl_status, f"✅ 完成 · 耗时 {elapsed:.1f}秒")
            self.root.after(0, _finish)
        except Exception:
            pass

    # ═══════════════════════════════════════
    #  统一文件夹合并处理（核心重构）
    # ═══════════════════════════════════════
    def _process_with_folder_groups(self, process_func, suffix, out):
        """统一处理逻辑：逐个视频处理，有文件夹组时处理后快速合并结果"""
        # 有文件夹组时，逐个处理每个视频，然后合并结果
        if self.folder_groups:
            total = len(self.folder_groups)
            for gi, group in enumerate(self.folder_groups):
                if self._cancel: break
                gname = group["name"]
                gvids = group["videos"]
                self._log(f"📁 [{gi+1}/{total}] 处理文件夹: {gname} ({len(gvids)}个视频)")
                self._set_status(f"📁 处理 {gname}...")

                if len(gvids) == 1:
                    # 单个视频直接处理
                    process_func(gvids[0], out, f"{gname}{suffix}{self._get_output_ext()}")
                else:
                    # 多个视频：逐个处理（支持并行），最后快速合并
                    processed = []
                    workers = self.parallel_var.get()
                    if workers > 1 and len(gvids) > 1:
                        # 并行处理
                        from concurrent.futures import ThreadPoolExecutor, as_completed
                        self._log(f"  🚀 并行处理 ({workers}路)...")
                        self._create_worker_slots(min(workers, len(gvids)))
                        # 用队列分派任务，让每个worker有独立状态
                        import queue
                        task_queue = queue.Queue()
                        for vi, vpath in enumerate(gvids):
                            task_queue.put((vi, vpath))
                        results = []
                        def worker_thread(worker_id):
                            while not self._cancel:
                                try:
                                    vi, vpath = task_queue.get_nowait()
                                except queue.Empty:
                                    break
                                self._update_worker(worker_id, os.path.basename(vpath), 0, "处理中...")
                                temp_out = os.path.join(out, f"_temp_{gname}_{vi:03d}.mp4")
                                try:
                                    process_func(vpath, out, os.path.basename(temp_out))
                                    if os.path.exists(temp_out):
                                        results.append((vi, temp_out))
                                    else:
                                        default_out = os.path.join(out, f"{os.path.splitext(os.path.basename(vpath))[0]}{suffix}{self._get_output_ext()}")
                                        if os.path.exists(default_out):
                                            results.append((vi, default_out))
                                    self._update_worker(worker_id, os.path.basename(vpath), 100, "✅ 完成")
                                except Exception as e:
                                    self._log(f"  ❌ 第{vi+1}个失败: {e}")
                                    self._update_worker(worker_id, os.path.basename(vpath), 0, "❌ 失败")
                                task_queue.task_done()
                        threads = []
                        for wi in range(min(workers, len(gvids))):
                            t = threading.Thread(target=worker_thread, args=(wi,), daemon=True)
                            t.start()
                            threads.append(t)
                        for t in threads:
                            t.join()
                        self._clear_worker_slots()
                        processed.sort(key=lambda x: x[0])
                        processed = [p[1] for p in processed]
                    else:
                        # 串行处理
                        for vi, vpath in enumerate(gvids):
                            if self._cancel: break
                            self._set_status(f"🎬 处理 {vi+1}/{len(gvids)}")
                            temp_out = os.path.join(out, f"_temp_{gname}_{vi:03d}.mp4")
                            process_func(vpath, out, os.path.basename(temp_out))
                            if os.path.exists(temp_out):
                                processed.append(temp_out)
                            else:
                                default_out = os.path.join(out, f"{os.path.splitext(os.path.basename(vpath))[0]}{suffix}{self._get_output_ext()}")
                                if os.path.exists(default_out):
                                    processed.append(default_out)

                    # 快速合并处理后的视频（-c copy，秒级完成）
                    if len(processed) > 1:
                        final_out = os.path.join(out, f"{gname}{suffix}{self._get_output_ext()}")
                        self._quick_concat(processed, final_out)
                        # 清理临时文件
                        for f in processed:
                            try: os.remove(f)
                            except: pass
                        self._log(f"  ✅ 合并完成: {gname}{suffix}{self._get_output_ext()}")
                    elif len(processed) == 1:
                        # 只有一个处理成功，重命名
                        try: os.rename(processed[0], os.path.join(out, f"{gname}{suffix}{self._get_output_ext()}"))
                        except: pass
            return

        # 无文件夹组，按视频列表处理
        videos = list(self.videos)
        if self.merge_var.get() and len(videos) > 1:
            # 手动合并模式：先合并再处理
            if self.merge_mode.get() == "folder":
                # 单个文件夹合并：直接使用已导入的视频
                if not self.folder_name and videos:
                    self.folder_name = os.path.basename(os.path.dirname(videos[0]))
                self._log(f"📂 单个文件夹合并 ({len(videos)}个视频 → 合并为1个)")
                self._set_status("🔗 合并视频中...")
                videos = self._merge_videos(videos, out)
            elif len(videos) > 1:
                if not self.folder_name and videos:
                    self.folder_name = os.path.basename(os.path.dirname(videos[0]))
                self._log("🔗 正在合并视频...")
                self._set_status("🔗 合并视频中...")
                videos = self._merge_videos(videos, out)

        for vpath in videos:
            if self._cancel: break
            process_func(vpath, out)

    # ═══════════════════════════════════════
    #  流水线处理（新增）
    # ═══════════════════════════════════════
    def _do_merge_files(self, vids, output_path):
        """合并多个视频文件（简化版，用于流水线）"""
        import tempfile
        import shutil

        if len(vids) < 2:
            self._log("  ⚠️ 可用视频不足")
            return

        # 获取基准timebase
        ref_tb = self._get_video_timebase(vids[0])
        self._log(f"  📊 基准timebase: {ref_tb}")

        # 统一转封装
        remux_dir = tempfile.mkdtemp(prefix='vpt_merge_')
        unified_files = []
        total = len(vids)
        for i, v in enumerate(vids):
            if self._cancel: break
            name = os.path.splitext(os.path.basename(v))[0]
            self._set_status(f"🔗 第{i+1}集/{total}集: {name}")
            self._update_progress((i + 1) / total * 50, f"第{i+1}集/{total}集")
            ext = os.path.splitext(v)[1].lower()
            cur_tb = self._get_video_timebase(v)
            if ext != '.mp4' or cur_tb != ref_tb:
                remux_path = os.path.join(remux_dir, f"part_{i:04d}.mp4")
                cmd = [self.ffmpeg, '-y', '-i', v,
                       '-c', 'copy', '-bsf:a', 'aac_adtstoasc',
                       '-video_track_timescale', ref_tb.replace('1/', ''),
                       remux_path]
                r = subprocess.run(cmd, capture_output=True, timeout=600)
                if r.returncode == 0:
                    unified_files.append(remux_path)
                    self._log(f"    ✅ 第{i+1}集 {name} → 转封装完成")
                else:
                    self._log(f"    ⚠️ 第{i+1}集 {name} → 转封装失败，跳过")
            else:
                unified_files.append(v)
                self._log(f"    ✅ 第{i+1}集 {name} → 无需转封装")

        if len(unified_files) < 2:
            self._log("  ⚠️ 可用视频不足")
            shutil.rmtree(remux_dir, ignore_errors=True)
            return

        # 创建concat列表
        list_file = os.path.join(remux_dir, "concat.txt")
        with open(list_file, "w", encoding="utf-8") as f:
            for v in unified_files:
                f.write(f"file '{v.replace(chr(92), '/')}'" + "\n")

        # 合并（实时进度）
        self._set_status(f"🔗 合并 {len(unified_files)} 集...")
        self._update_progress(60, f"合并{len(unified_files)}集")
        self._log(f"  🔗 合并 {len(unified_files)} 集...")

        # 先算总时长
        total_dur = 0
        for v in unified_files:
            try:
                r = subprocess.run([self.ffprobe, '-v', 'quiet', '-show_entries',
                                   'format=duration', '-print_format', 'json', v],
                                  capture_output=True, text=True, timeout=30)
                import json
                d = json.loads(r.stdout)
                total_dur += float(d['format'].get('duration', 0))
            except:
                pass

        cmd = [self.ffmpeg, '-y', '-fflags', '+discardcorrupt',
               '-f', 'concat', '-safe', '0', '-i', list_file,
               '-c', 'copy', '-movflags', '+faststart', output_path]

        proc = subprocess.Popen(cmd, stdout=subprocess.PIPE, stderr=subprocess.PIPE)
        self._current_proc = proc

        import re
        last_pct = 60
        last_log_time = 0
        while proc.poll() is None:
            line = proc.stderr.readline()
            if line:
                line = line.decode('utf-8', errors='ignore').strip()
                # 解析 ffmpeg time= 输出
                m = re.search(r'time=(\d+):(\d+):(\d+\.?\d*)', line)
                if m and total_dur > 0:
                    h, mi, s = float(m.group(1)), float(m.group(2)), float(m.group(3))
                    cur = h * 3600 + mi * 60 + s
                    pct = 60 + (cur / total_dur) * 35  # 60-95%
                    if pct - last_pct >= 1:
                        self._update_progress(pct, f"合并中 {cur:.0f}s/{total_dur:.0f}s")
                        self._set_status(f"🔗 合并中 {cur:.0f}s/{total_dur:.0f}s")
                        # 每5秒输出一次日志
                        now = time.time()
                        if now - last_log_time >= 5:
                            self._log(f"  ⏳ 合并进度: {cur:.0f}s/{total_dur:.0f}s ({pct:.0f}%)")
                            last_log_time = now
                        last_pct = pct
                # 解析 frame= 输出（流拷贝模式可能没有 time=）
                elif 'frame=' in line:
                    # 尝试从输出文件大小估算进度
                    if os.path.exists(output_path):
                        cur_size = os.path.getsize(output_path)
                        # 估算总大小（基于时长和码率）
                        if total_dur > 0:
                            est_size = total_dur * 2000 * 1000 / 8  # 假设2Mbps
                            pct = 60 + min(cur_size / est_size, 1) * 35
                            if pct - last_pct >= 1:
                                self._update_progress(pct, f"合并中 {cur_size/1048576:.0f}MB")
                                self._set_status(f"🔗 合并中 {cur_size/1048576:.0f}MB")
                                last_pct = pct

        proc.wait()
        self._current_proc = None

        shutil.rmtree(remux_dir, ignore_errors=True)

        if proc.returncode == 0:
            self._update_progress(100)  # 100%
            self._set_status("✅ 合并完成")
            self._log(f"  ✅ 合并成功: {os.path.basename(output_path)}")
        else:
            self._set_status("❌ 合并失败")
            err = proc.stderr.read().decode('utf-8', errors='ignore')[-300:]
            self._log(f"  ❌ 合并失败: {err}")

    def _process_pipeline(self, out):
        """流水线模式：按顺序执行勾选的步骤"""
        # 从 pipe_steps 列表获取步骤（按用户拖动的顺序）
        steps = []
        if hasattr(self, 'pipe_steps'):
            for step in self.pipe_steps:
                if step["var"].get():
                    steps.append(step["id"])
        else:
            # 兼容旧版本
            if hasattr(self, 'pipe_rotate_var') and self.pipe_rotate_var.get(): steps.append("rotate")
            if hasattr(self, 'pipe_frame_var') and self.pipe_frame_var.get(): steps.append("frame")
            if hasattr(self, 'pipe_pip_var') and self.pipe_pip_var.get(): steps.append("pip")
            if hasattr(self, 'pipe_split_var') and self.pipe_split_var.get(): steps.append("split")
            if hasattr(self, 'pipe_merge_var') and self.pipe_merge_var.get(): steps.append("merge")
            if hasattr(self, 'pipe_intro_var') and self.pipe_intro_var.get(): steps.append("intro")
            if hasattr(self, 'pipe_fix_var') and self.pipe_fix_var.get(): steps.append("fix")

        if not steps:
            self._log("❌ 未选择任何步骤"); return

        step_names = {"rotate": "横转竖", "frame": "套框", "pip": "画中画", 
                      "split": "分割", "merge": "合并", "intro": "片头片尾", "fix": "帧修复",
                      "trim": "裁剪", "sr": "超分"}
        self._log(f"🔗 流水线: {' → '.join(step_names[s] for s in steps)}")

        # 如果勾选了"合并"步骤
        has_merge = "merge" in steps
        remaining_steps = [s for s in steps if s != "merge"]

        if has_merge:
            # 每个文件夹组独立合并+后续处理
            items = []
            if self.folder_groups:
                for group in self.folder_groups:
                    items.append(("group", group))
            else:
                items.append(("all_videos", {"name": self.folder_name or "output", "videos": list(self.videos)}))

            total_items = len(items)
            for idx, (item_type, item) in enumerate(items):
                if self._cancel: break

                gname = item["name"]
                all_videos = item["videos"]

                if len(all_videos) < 2:
                    self._log(f"⚠️ [{gname}] 需要至少2个视频，跳过合并")
                    continue

                self._log(f"\n📁 [{idx+1}/{total_items}] {gname} - 合并 {len(all_videos)} 个视频...")
                self._set_status(f"🔗 合并 {gname}...")
                merged_path = os.path.join(out, f"{gname}{self._get_output_ext()}")

                # 用合并函数处理
                self._do_merge_files(all_videos, merged_path)

                if not os.path.exists(merged_path):
                    self._log(f"❌ [{gname}] 合并失败，跳过")
                    continue

                self._log(f"✅ [{gname}] 合并完成")

                # 合并后走剩余步骤
                if not remaining_steps:
                    # 没有后续步骤，合并文件就是最终结果
                    continue

                current = merged_path
                temp_files = [merged_path]  # 合并文件也是临时文件
                for si, step in enumerate(remaining_steps):
                    if self._cancel: break
                    suffix = f"_{step_names[step]}"
                    is_last = (si == len(remaining_steps) - 1)
                    out_name = f"{gname}{suffix}{self._get_output_ext()}" if is_last else f"{gname}_temp_{step}.mp4"
                    if not is_last:
                        temp_files.append(os.path.join(out, f"{gname}_temp_{step}.mp4"))
                    current = self._pipeline_step(step, current, out, out_name)
                    if current is None:
                        self._log(f"❌ [{gname}] 步骤{step_names[step]}失败，跳过后续步骤")
                        break

                # 清理所有临时文件（包括合并文件）
                for f in temp_files:
                    if os.path.exists(f):
                        try:
                            os.remove(f)
                        except:
                            pass
                self._pipeline_cleanup(gname, remaining_steps, out)

            if not self._cancel:
                self._log(f"\n✅ 流水线处理完成！")
            return

        # 没有合并步骤，走原来的逻辑
        # 对每个视频/文件夹组，依次执行所有步骤
        items = []
        if self.folder_groups:
            for group in self.folder_groups:
                items.append(("group", group))
        else:
            for v in self.videos:
                items.append(("video", v))

        total_items = len(items)
        for idx, (item_type, item) in enumerate(items):
            if self._cancel: break

            if item_type == "group":
                gname = item["name"]
                gvids = item["videos"]
                self._log(f"\n📁 [{idx+1}/{total_items}] {gname} ({len(gvids)}个视频)")

                if len(gvids) == 1:
                    # 单个视频直接流水线
                    current = gvids[0]
                    for si, step in enumerate(steps):
                        if self._cancel: break
                        suffix = f"_{step_names[step]}"
                        out_name = f"{gname}{suffix}{self._get_output_ext()}" if si == len(steps) - 1 else f"{gname}_temp_{step}.mp4"
                        current = self._pipeline_step(step, current, out, out_name)
                        if current is None:
                            self._log(f"❌ 步骤{step_names[step]}失败，跳过后续步骤")
                            break
                    self._pipeline_cleanup(gname, steps, out)
                else:
                    # 多个视频：逐个走流水线，最后快速合并
                    processed = []
                    temp_files = []  # 记录所有临时文件
                    for vi, vpath in enumerate(gvids):
                        if self._cancel: break
                        self._set_status(f"🎬 流水线 {vi+1}/{len(gvids)}")
                        current = vpath
                        for si, step in enumerate(steps):
                            if self._cancel: break
                            suffix = f"_{step_names[step]}"
                            temp_name = f"_temp_{gname}_{vi:03d}_{step}.mp4"
                            last_step = (si == len(steps) - 1)
                            out_name = f"_temp_{gname}_{vi:03d}_final.mp4" if last_step else temp_name
                            if not last_step:
                                temp_files.append(os.path.join(out, temp_name))
                            current = self._pipeline_step(step, current, out, out_name)
                            if current is None:
                                self._log(f"❌ 步骤{step_names[step]}失败")
                                break
                        if current and os.path.exists(current):
                            processed.append(current)
                            if last_step:
                                temp_files.append(current)  # 最后的临时文件也需要清理

                    # 快速合并
                    if len(processed) > 1:
                        final_suffix = f"_{step_names[steps[-1]]}"
                        final_out = os.path.join(out, f"{gname}{final_suffix}{self._get_output_ext()}")
                        self._quick_concat(processed, final_out)
                        # 清理所有临时文件
                        for f in temp_files:
                            if os.path.exists(f):
                                try: os.remove(f)
                                except: pass
                        self._log(f"  ✅ 合并完成: {os.path.basename(final_out)}")
                    elif len(processed) == 1:
                        # 只有一个视频处理成功，重命名为最终文件
                        final_suffix = f"_{step_names[steps[-1]]}"
                        final_out = os.path.join(out, f"{gname}{final_suffix}{self._get_output_ext()}")
                        if os.path.exists(final_out):
                            try: os.remove(final_out)
                            except: pass
                        os.rename(processed[0], final_out)
                        if hasattr(self, "_flac24_files"): self._flac24_files.append(final_out)
                        self._log(f"  ✅ 完成: {os.path.basename(final_out)}")

                    # 清理中间临时文件
                    self._pipeline_cleanup(gname, steps, out)
            else:
                # 单个视频
                vpath = item
                basename = os.path.splitext(os.path.basename(vpath))[0]
                self._log(f"\n🎬 [{idx+1}/{total_items}] {basename}")

                current = vpath
                for si, step in enumerate(steps):
                    if self._cancel: break
                    suffix = f"_{step_names[step]}"
                    out_name = f"{basename}{suffix}{self._get_output_ext()}" if si == len(steps) - 1 else f"{basename}_temp_{step}.mp4"
                    current = self._pipeline_step(step, current, out, out_name)
                    if current is None:
                        self._log(f"❌ 步骤{step_names[step]}失败，跳过后续步骤")
                        break

                self._pipeline_cleanup(basename, steps, out)

        if not self._cancel:
            self._log(f"\n✅ 流水线处理完成！共 {total_items} 个项目")

    def _pipeline_step(self, step, input_path, out, out_name):
        """执行流水线中的单个步骤，返回输出路径"""
        if step == "rotate":
            self._set_status(f"🔄 横转竖: {os.path.basename(input_path)}")
            return self._process_rotate_single(input_path, out, out_name, return_path=True)
        elif step == "frame":
            self._set_status(f"🖼 套框: {os.path.basename(input_path)}")
            return self._process_frame_single(input_path, out, out_name, return_path=True)
        elif step == "pip":
            self._set_status(f"📺 画中画: {os.path.basename(input_path)}")
            return self._process_pip_single_wrapper(input_path, out, out_name, return_path=True)
        elif step == "trim":
            self._set_status(f"✂ 裁剪: {os.path.basename(input_path)}")
            return self._process_trim_single(input_path, out, out_name, return_path=True)
        elif step == "sr":
            self._set_status(f"🔍 超分: {os.path.basename(input_path)}")
            return self._process_sr_single(input_path, out, out_name, return_path=True)
        elif step == "split":
            self._set_status(f"✂ 分割: {os.path.basename(input_path)}")
            # 分割会生成多个文件，跳过
            self._log("  ⚠️ 分割步骤在流水线中跳过，请单独使用")
            return input_path
        elif step == "merge":
            self._set_status(f"🔗 合并: {os.path.basename(input_path)}")
            # 合并需要多个文件，单个文件直接返回
            return input_path
        elif step == "intro":
            self._set_status(f"🎬 片头片尾: {os.path.basename(input_path)}")
            self._append_intro_outro(input_path)
            return input_path
        elif step == "fix":
            self._set_status(f"🔧 帧修复: {os.path.basename(input_path)}")
            # 帧修复需要片头片尾视频，跳过
            self._log("  ⚠️ 帧修复步骤在流水线中跳过，请单独使用")
            return input_path
        return None

    def _pipeline_cleanup(self, basename, steps, out):
        """清理流水线中间临时文件"""
        if len(steps) <= 1:
            return
        # 清理所有可能的临时文件格式
        patterns_to_clean = []
        for step in steps[:-1]:
            # 格式1: {basename}_temp_{step}.mp4 (单个视频)
            patterns_to_clean.append(f"{basename}_temp_{step}.mp4")
            # 格式2: _temp_{basename}_*_{step}.mp4 (多个视频，逐个处理)
            patterns_to_clean.append(f"_temp_{basename}_*_{step}.mp4")
            # 格式3: _temp_{basename}_*_final.mp4 (多个视频，最后一步的临时文件)
            patterns_to_clean.append(f"_temp_{basename}_*_final.mp4")
        
        # 额外清理：如果最后一步是合并，清理合并前的临时文件
        if "merge" in steps:
            patterns_to_clean.append(f"_temp_{basename}_*_final.mp4")
        
        import glob
        cleaned = 0
        for pattern in patterns_to_clean:
            full_pattern = os.path.join(out, pattern)
            for f in glob.glob(full_pattern):
                if os.path.exists(f):
                    try:
                        os.remove(f)
                        cleaned += 1
                    except:
                        pass
        
        # 也清理 _rotated_tmp 开头的临时文件
        for f in glob.glob(os.path.join(out, "_rotated_tmp*")):
            if os.path.exists(f):
                try:
                    os.remove(f)
                    cleaned += 1
                except:
                    pass
        
        if cleaned > 0:
            self._log(f"  🗑 清理了 {cleaned} 个临时文件")

    # ═══════════════════════════════════════
    #  套框处理
    # ═══════════════════════════════════════
    def _process_frame_single(self, vpath, out, out_name=None, return_path=False):
        self._log(f"🖼 处理: {os.path.basename(vpath)}")
        self._set_status("🖼 处理中...")

        info = self._get_video_info(vpath)
        x, y, w, h = self.frame_roi
        w, h = w // 2 * 2, h // 2 * 2
        codec = self.codec_var.get()
        bitrate = self._get_target_bitrate(vpath)

        converted_tmp = None
        rotated_tmp = None
        orig_vpath = vpath
        
        # 先旋转视频（如果需要），旋转时直接完成格式转换和编码
        rot = getattr(self, 'frame_rotation', 0)
        if rot != 0:
            rot_tmp = os.path.join(out, "_rotated_tmp.mp4")
            self._log(f"  🔄 旋转视频 {rot}°...")
            # 用transpose实现真正的宽高交换
            if rot == 90:
                vf = 'transpose=1'
            elif rot == -90:
                vf = 'transpose=2'
            elif rot == 180:
                vf = 'transpose=1,transpose=1'
            else:
                import math as _math
                vf = f'rotate={_math.radians(rot)}:fillcolor=black'
            # 旋转时直接完成格式转换（跳过单独的 _ensure_nvenc_compatible）
            rot_cmd = ['ffmpeg', '-y', '-hwaccel', 'cuda', '-i', vpath,
                       '-vf', f'{vf},format=yuv420p',
                       '-map', '0:v', '-map', '0:a?',
                       '-c:v', 'hevc_nvenc', '-preset', 'p1', '-b:v', f'{int(bitrate)}k',
                       '-c:a', 'copy', '-movflags', '+faststart', rot_tmp]
            rr = self._run_ffmpeg_progress(rot_cmd, info.get("duration", 600), timeout=7200, outpath=rot_tmp, bitrate_kbps=int(bitrate))
            if rr == 0 and os.path.exists(rot_tmp):
                vpath = rot_tmp
                rotated_tmp = rot_tmp
                info = self._get_video_info(vpath)
                self._log(f"  ✅ 旋转完成: {info.get('width', '?')}x{info.get('height', '?')}")
            else:
                self._log("  ⚠️ 旋转失败，使用原始视频")
        elif 'nvenc' in codec:
            # 没有旋转但需要格式转换
            vpath = self._ensure_nvenc_compatible(vpath, out)
            if vpath != orig_vpath:
                converted_tmp = vpath
                new_info = self._get_video_info(vpath)
                if new_info.get("duration"):
                    info = new_info
                    self._log(f"  📊 转换后: {info.get('width', '?')}x{info.get('height', '?')} {info.get('duration', 0):.0f}s")

        if out_name:
            name = out_name
        elif self.folder_name:
            name = f"{self.folder_name}_套框{self._get_output_ext()}"
        else:
            name = os.path.splitext(os.path.basename(vpath))[0] + f"_套框{self._get_output_ext()}"
        outpath = os.path.join(out, name)

        ext = os.path.splitext(self.frame_template)[1].lower()
        is_video_template = ext in VIDEO_EXTS

        rot_map = "[out]"

        if is_video_template:
            t_info = self._get_video_info(self.frame_template)
            main_dur = info.get("duration")
            if not main_dur:
                self._log("  ❌ 无法获取正片时长，请检查视频文件")
                return None if return_path else None
            t_dur = t_info.get("duration", 0)
            # 模板短于正片 → 先快速拼接到正片长度，避免 -stream_loop 慢速循环
            if t_dur > 0 and t_dur < main_dur:
                loops = int(main_dur / t_dur) + 1
                self._log(f"  🔄 模板({t_dur:.0f}s) < 正片({main_dur:.0f}s)，快速拼接{loops}次")
                # 用 concat 快速拼接（不重编码）
                import tempfile
                concat_list = os.path.join(tempfile.gettempdir(), "_template_concat.txt")
                looped_template = os.path.join(out, "_looped_template.mp4")
                with open(concat_list, 'w', encoding='utf-8') as f:
                    for _ in range(loops):
                        f.write(f"file '{self.frame_template.replace(chr(92), '/')}'\n")
                concat_cmd = [self.ffmpeg, '-y', '-f', 'concat', '-safe', '0', '-i', concat_list,
                              '-c', 'copy', '-t', str(main_dur), looped_template]
                r_concat = subprocess.run(concat_cmd, capture_output=True, timeout=300)
                if r_concat.returncode == 0 and os.path.exists(looped_template):
                    self._log(f"  ✅ 模板拼接完成")
                    actual_template = looped_template
                else:
                    self._log(f"  ⚠️ 拼接失败，使用原始方式")
                    actual_template = self.frame_template
                    loops = int(main_dur / t_dur) + 1
                cmd = ['ffmpeg', '-y', '-hwaccel', 'cuda', '-i', actual_template,
                       '-hwaccel', 'cuda', '-i', vpath]
            else:
                self._log(f"  ✂️ 模板({t_dur:.0f}s) >= 正片({main_dur:.0f}s)，裁剪到正片时长")
                actual_template = self.frame_template
                cmd = ['ffmpeg', '-y', '-hwaccel', 'cuda', '-i', self.frame_template,
                       '-hwaccel', 'cuda', '-i', vpath]
            vf = (f"[1:v]scale={w}:{h}:force_original_aspect_ratio=decrease[vid];"
                  f"[0:v][vid]overlay={x}:{y}[out]")
            cmd.extend(['-filter_complex', vf, '-map', rot_map, '-map', '1:a?', '-t', str(main_dur)])
        else:
            main_dur = info.get("duration")
            if not main_dur:
                self._log("  ❌ 无法获取正片时长，请检查视频文件")
                return None if return_path else None
            cmd = ['ffmpeg', '-y', '-hwaccel', 'cuda', '-i', self.frame_template,
                   '-hwaccel', 'cuda', '-i', vpath]
            vf = (f"[1:v]scale={w}:{h}:force_original_aspect_ratio=decrease[vid];"
                  f"[0:v][vid]overlay={x}:{y}[out]")
            cmd.extend(['-filter_complex', vf, '-map', rot_map, '-map', '1:a?',
                        '-t', str(main_dur)])

        cmd.extend(self._encode_args(codec, bitrate))
        cmd.extend(['-movflags', '+faststart'])
        cmd.append(outpath)

        # DEBUG: 打印完整命令
        self._log(f"  🔧 音频编码: {self.audio_codec_var.get()} | 采样率: {self.audio_sample_rate_var.get()} | 位深: {self.audio_bit_depth_var.get()}")
        self._log(f"  📋 完整命令: {' '.join(cmd[:20])}...")

        r = self._run_ffmpeg_progress(cmd, main_dur, timeout=14400, outpath=outpath, bitrate_kbps=int(bitrate))
        # 清理拼接的模板临时文件
        if 'looped_template' in dir() and looped_template and os.path.exists(looped_template):
            try: os.remove(looped_template)
            except: pass
        if r != 0 and 'nvenc' in codec:
            self._log("❌ NVENC编码失败，请检查驱动或手动切换为软件编码")
        if r == 0:
            if hasattr(self, "_flac24_files"): self._flac24_files.append(outpath)
            self._log(f"  ✅ 完成: {name}")
            self._append_intro_outro(outpath)
            self._mark_processed(orig_vpath)
            if converted_tmp and os.path.exists(converted_tmp):
                try: os.remove(converted_tmp)
                except: pass
            if rotated_tmp and os.path.exists(rotated_tmp):
                try: os.remove(rotated_tmp)
                except: pass
            return outpath if return_path else None
        else:
            self._log(f"  ❌ 失败 (code={r})")
            if converted_tmp and os.path.exists(converted_tmp):
                try: os.remove(converted_tmp)
                except: pass
            if rotated_tmp and os.path.exists(rotated_tmp):
                try: os.remove(rotated_tmp)
                except: pass
            return None

    # ═══════════════════════════════════════
    #  裁剪处理
    # ═══════════════════════════════════════
    def _process_trim_single(self, vpath, out, out_name=None, return_path=False):
        """裁剪视频：删除开头和/或结尾指定秒数"""
        trim_start = self.trim_start_var.get()
        trim_end = self.trim_end_var.get()
        
        if trim_start <= 0 and trim_end <= 0:
            # 无需裁剪
            return vpath
        
        info = self._get_video_info(vpath)
        duration = info.get("duration", 0)
        if not duration:
            self._log("  ❌ 无法获取视频时长")
            return None if return_path else None
        
        # 计算裁剪后的起止时间
        start_time = trim_start
        end_time = duration - trim_end
        
        if start_time >= end_time:
            self._log(f"  ❌ 裁剪参数无效: 删开头{trim_start}s + 删结尾{trim_end}s > 总时长{duration:.0f}s")
            return None if return_path else None
        
        new_duration = end_time - start_time
        
        if out_name:
            name = out_name
        else:
            name = os.path.splitext(os.path.basename(vpath))[0] + f"_trimmed{self._get_output_ext()}"
        outpath = os.path.join(out, name)
        
        self._log(f"  ✂ 裁剪: 删除开头{trim_start}s + 删除结尾{trim_end}s (保留{new_duration:.0f}s)")
        
        cmd = [self.ffmpeg, '-y', '-ss', str(start_time), '-i', vpath,
               '-t', str(new_duration),
               '-c:v', 'copy', '-c:a', 'copy',
               '-avoid_negative_ts', 'make_zero',
               '-movflags', '+faststart', outpath]
        
        r = self._run_ffmpeg_progress(cmd, new_duration, timeout=7200, outpath=outpath, bitrate_kbps=5000)
        if r == 0 and os.path.exists(outpath):
            self._log(f"  ✅ 裁剪完成: {name}")
            return outpath if return_path else None
        else:
            self._log(f"  ❌ 裁剪失败")
            return None if return_path else None

    # ═══════════════════════════════════════
    #  超分辨率处理
    # ═══════════════════════════════════════
    def _process_sr_single(self, vpath, out, out_name=None, return_path=False):
        """超分辨率：使用 AnimeJaNai 或 Video2X快 放大视频"""
        sr_tool = self.sr_tool_var.get()
        sr_scale = self.sr_scale_var.get()
        
        # 工具路径
        sr_dir = r"C:\tmp\sr_tools"
        if sr_tool == "animejanai":
            return self._process_animejanai(vpath, out, out_name, sr_scale, return_path)
        elif sr_tool == "video2x_fast":
            exe_path = os.path.join(sr_dir, "video2x.exe")
            return self._process_video2x_fast(vpath, out, out_name, sr_scale, exe_path, return_path)
        elif sr_tool == "ffmpeg_sr":
            return self._process_ffmpeg_sr(vpath, out, out_name, sr_scale, return_path)
        elif sr_tool == "mpv_sr":
            self._log("  ⚠️ mpv超分已移除，使用AnimeJaNai代替")
            return self._process_animejanai(vpath, out, out_name, sr_scale, return_path)
        else:
            self._log(f"  ❌ 未知超分工具: {sr_tool}")
            return None if return_path else None

    def _process_rife_interpolation(self, vpath, out_dir, target_fps=60, return_path=False):
        """使用RIFE-NCNN-Vulkan进行插帧处理"""
        import shutil
        import tempfile

        # 查找RIFE工具
        sr_dir = r"C:\tmp\sr_tools"
        rife_exe = os.path.join(sr_dir, "rife-ncnn-vulkan.exe")
        if not os.path.exists(rife_exe):
            # 尝试其他路径
            for p in [r"C:\tmp\rife-ncnn-vulkan.exe",
                      os.path.join(os.path.dirname(self.ffmpeg), "rife-ncnn-vulkan.exe")]:
                if os.path.exists(p):
                    rife_exe = p
                    break

        if not os.path.exists(rife_exe):
            self._log("  ❌ 未找到rife-ncnn-vulkan.exe，请下载放到 C:\\tmp\\sr_tools\\")
            self._log("  下载: https://github.com/megvii-research/ECCV2022-RIFE/releases")
            return None if return_path else None

        # 获取源视频信息
        info = self._get_video_info(vpath)
        src_fps = float(info.get("fps", 24))
        duration = info.get("duration", 0)

        # 计算插帧倍数
        if target_fps <= src_fps:
            self._log(f"  ⚠️ 目标帧率({target_fps}fps) <= 源帧率({src_fps}fps)，跳过插帧")
            return vpath if return_path else None

        # 计算需要插帧的倍数（RIFE只支持2x、4x、8x等2的幂次）
        # 选择最小的倍数使得插帧后帧率 >= 目标帧率
        ratio = target_fps / src_fps
        if ratio <= 1:
            interp_factor = 1  # 不需要插帧
        elif ratio <= 2:
            interp_factor = 2
        elif ratio <= 4:
            interp_factor = 4
        elif ratio <= 8:
            interp_factor = 8
        else:
            interp_factor = 8  # 最大8倍

        actual_fps = src_fps * interp_factor
        self._log(f"  🎬 插帧: {src_fps:.2f}fps → {actual_fps:.0f}fps ({interp_factor}x)")
        if actual_fps > target_fps:
            self._log(f"  📝 最终输出将调整为: {target_fps}fps")

        # 创建临时目录
        temp_dir = tempfile.mkdtemp(prefix="rife_")
        frames_in = os.path.join(temp_dir, "input")
        frames_out = os.path.join(temp_dir, "output")
        os.makedirs(frames_in)
        os.makedirs(frames_out)

        try:
            # 提取帧
            self._log("  提取视频帧...")
            extract_cmd = [self.ffmpeg, '-y', '-hwaccel', 'cuda', '-i', vpath,
                          '-qscale:v', '2',
                          os.path.join(frames_in, "frame_%08d.png")]
            proc = subprocess.Popen(extract_cmd, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                                   encoding='utf-8', errors='replace')
            proc.wait(timeout=7200)
            if proc.returncode != 0:
                # CUDA失败，降级软解
                self._log("  CUDA解码失败，降级为CPU解码...")
                extract_cmd = [self.ffmpeg, '-y', '-i', vpath,
                              '-qscale:v', '2',
                              os.path.join(frames_in, "frame_%08d.png")]
                proc = subprocess.Popen(extract_cmd, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                                       encoding='utf-8', errors='replace')
                proc.wait(timeout=7200)
                if proc.returncode != 0:
                    self._log("  帧提取失败")
                    return None if return_path else None

            # 统计帧数
            frame_files = sorted([f for f in os.listdir(frames_in) if f.endswith('.png')])
            frame_count = len(frame_files)
            self._log(f"  共 {frame_count} 帧")

            if frame_count == 0:
                self._log("  没有提取到帧")
                return None if return_path else None

            # RIFE插帧
            self._log(f"  RIFE {interp_factor}x 插帧处理中...")
            rife_cmd = [rife_exe, '-i', frames_in, '-o', frames_out,
                       '-n', str(interp_factor), '-f', 'png']

            self._set_status(f"RIFE {interp_factor}x 插帧中... (0/{frame_count})")
            rife_proc = subprocess.Popen(rife_cmd, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                                        encoding='utf-8', errors='replace', bufsize=1)
            done_count = 0
            for line in rife_proc.stdout:
                line = line.strip()
                if '%' in line:
                    try:
                        pct_str = line.split('%')[0].strip().split()[-1]
                        pct = float(pct_str)
                        done_count = int(pct / 100 * frame_count)
                        self._set_status(f"RIFE {interp_factor}x: {done_count}/{frame_count} ({pct:.0f}%)")
                    except:
                        pass
            rife_proc.wait(timeout=14400)
            if rife_proc.returncode != 0:
                self._log(f"  RIFE插帧失败")
                return None if return_path else None

            # 合并帧
            self._log("  📥 合并视频...")
            name = os.path.splitext(os.path.basename(vpath))[0] + f"_{int(target_fps)}fps{self._get_output_ext()}"
            outpath = os.path.join(out_dir, name)

            # 如果实际帧率超过目标帧率，使用vfr调整到目标帧率
            if actual_fps > target_fps:
                # 先合并为实际帧率的视频
                temp_outpath = os.path.join(out_dir, "temp_interp.mp4")
                merge_cmd = [self.ffmpeg, '-y',
                            '-framerate', str(actual_fps),
                            '-i', os.path.join(frames_out, "frame_%08d.png"),
                            '-i', vpath,
                            '-map', '0:v', '-map', '1:a?',
                            '-c:v', 'hevc_nvenc', '-preset', 'p1',
                            '-pix_fmt', 'yuv420p',
                            '-c:a', 'copy',
                            '-movflags', '+faststart', temp_outpath]

                # 如果有码率设置
                bitrate = self._get_target_bitrate(vpath)
                if bitrate > 0:
                    merge_cmd = [self.ffmpeg, '-y',
                                '-framerate', str(actual_fps),
                                '-i', os.path.join(frames_out, "frame_%08d.png"),
                                '-i', vpath,
                                '-map', '0:v', '-map', '1:a?',
                                '-c:v', 'hevc_nvenc', '-preset', 'p1', '-b:v', f'{int(bitrate)}k',
                                '-pix_fmt', 'yuv420p',
                                '-c:a', 'copy',
                                '-movflags', '+faststart', temp_outpath]

                r = self._run_ffmpeg_progress(merge_cmd, duration, timeout=7200, outpath=temp_outpath, bitrate_kbps=5000)
                if r != 0 or not os.path.exists(temp_outpath):
                    self._log("  ❌ 合并失败")
                    return None if return_path else None

                # 调整帧率到目标帧率
                self._log(f"  📝 调整帧率: {actual_fps:.0f}fps → {target_fps}fps")
                adjust_cmd = [self.ffmpeg, '-y', '-i', temp_outpath,
                             '-c:v', 'hevc_nvenc', '-preset', 'p1',
                             '-r', str(target_fps),
                             '-pix_fmt', 'yuv420p',
                             '-c:a', 'copy',
                             '-movflags', '+faststart', outpath]

                if bitrate > 0:
                    adjust_cmd = [self.ffmpeg, '-y', '-i', temp_outpath,
                                 '-c:v', 'hevc_nvenc', '-preset', 'p1',
                                 '-r', str(target_fps),
                                 '-b:v', f'{int(bitrate)}k',
                                 '-pix_fmt', 'yuv420p',
                                 '-c:a', 'copy',
                                 '-movflags', '+faststart', outpath]

                r = self._run_ffmpeg_progress(adjust_cmd, duration, timeout=7200, outpath=outpath, bitrate_kbps=5000)

                # 清理临时文件
                try:
                    os.remove(temp_outpath)
                except:
                    pass

                if r == 0 and os.path.exists(outpath):
                    self._log(f"  ✅ 插帧完成: {name}")
                    return outpath if return_path else None
                else:
                    self._log("  ❌ 帧率调整失败")
                    if os.path.exists(outpath):
                        try: os.remove(outpath)
                        except: pass
                    return None if return_path else None
            else:
                # 直接合并为目标帧率
                merge_cmd = [self.ffmpeg, '-y',
                            '-framerate', str(actual_fps),
                            '-i', os.path.join(frames_out, "frame_%08d.png"),
                            '-i', vpath,
                            '-map', '0:v', '-map', '1:a?',
                            '-c:v', 'hevc_nvenc', '-preset', 'p1',
                            '-pix_fmt', 'yuv420p',
                            '-c:a', 'copy',
                            '-movflags', '+faststart', outpath]

                # 如果有码率设置
                bitrate = self._get_target_bitrate(vpath)
                if bitrate > 0:
                    merge_cmd = [self.ffmpeg, '-y',
                                '-framerate', str(actual_fps),
                                '-i', os.path.join(frames_out, "frame_%08d.png"),
                                '-i', vpath,
                                '-map', '0:v', '-map', '1:a?',
                                '-c:v', 'hevc_nvenc', '-preset', 'p1', '-b:v', f'{int(bitrate)}k',
                                '-pix_fmt', 'yuv420p',
                                '-c:a', 'copy',
                                '-movflags', '+faststart', outpath]

                r = self._run_ffmpeg_progress(merge_cmd, duration, timeout=7200, outpath=outpath, bitrate_kbps=5000)
                if r == 0 and os.path.exists(outpath):
                    self._log(f"  ✅ 插帧完成: {name}")
                    return outpath if return_path else None
                else:
                    self._log("  ❌ 合并失败")
                    return None if return_path else None

        finally:
            # 清理临时文件
            try:
                shutil.rmtree(temp_dir, ignore_errors=True)
            except:
                pass

    def _nvenc_fallback(self, orig_cmd, outpath, dur):
        """NVENC失败时不降级到CPU，直接报错"""
        self._log("❌ NVENC编码失败！请检查显卡驱动")
        self._log("  提示: 确保已安装最新NVIDIA驱动，且ffmpeg支持NVENC")

    def _ensure_nvenc_compatible(self, vpath, out_dir):
        info = self._get_video_info(vpath)
        pix_fmt = info.get('pix_fmt', '')
        # 如果获取失败或已经是yuv420p，跳过转换
        if not pix_fmt or pix_fmt == 'yuv420p':
            if not pix_fmt:
                self._log(f"  ⚠️ 无法检测像素格式，跳过转换")
            return vpath
        self._log(f"🔄 转换格式: {pix_fmt} → yuv420p (NVENC兼容)")
        base = os.path.splitext(os.path.basename(vpath))[0]
        out_path = os.path.join(out_dir, f"{base}_converted{self._get_output_ext()}")
        cmd = ['ffmpeg', '-y', '-hwaccel', 'cuda', '-i', vpath, '-pix_fmt', 'yuv420p',
               '-map', '0:v', '-map', '0:a?',
               '-c:v', 'hevc_nvenc', '-preset', 'p1', '-rc', 'vbr', '-b:v', '6000k',
               '-c:a', 'copy', '-movflags', '+faststart', out_path]
        r = subprocess.run(cmd, stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL, timeout=7200)
        if r.returncode == 0:
            self._log("✅ 格式转换完成")
            return out_path
        else:
            self._log("⚠️ 格式转换失败，使用原始文件")
            if os.path.exists(out_path):
                try: os.remove(out_path)
                except: pass
            return vpath

    # ═══════════════════════════════════════
    #  画中画处理
    # ═══════════════════════════════════════
    def _process_pip_single_wrapper(self, vpath, out, out_name=None, return_path=False):
        """画中画包装器：处理单个视频"""
        if not self.pip_template or "center" not in self.pip_regions:
            self._log("❌ 未设置画中画模板/区域"); return None

        if out_name:
            name = out_name
        elif self.folder_name:
            name = f"{self.folder_name}_画中画{self._get_output_ext()}"
        else:
            name = os.path.splitext(os.path.basename(vpath))[0] + f"_画中画{self._get_output_ext()}"

        # 分段功能已移除，逐个视频处理避免合并损坏

        result = self._process_pip_single(vpath, out, name)
        if result == 0:
            result_path = os.path.join(out, name)
            return result_path if return_path else None
        return None

    def _process_pip_single(self, center_input, out, out_name, do_merge=False, total_duration=None):
        """处理画中画"""
        if isinstance(center_input, list):
            center_files = center_input
        else:
            center_files = [center_input]

        if total_duration is None:
            total_duration = sum(self._get_real_duration(f) for f in center_files)

        # 分段功能已移除

        if not self.pip_template:
            self._log("❌ 未设置模板图片"); return
        if not self.pip_regions:
            self._log("❌ 未设置区域"); return
        if "center" not in self.pip_regions:
            self._log("❌ 未设置正片区域"); return

        self._log(f"📊 开始处理画中画: {out_name}")
        self._log(f"  模板: {os.path.basename(self.pip_template)}")
        self._log(f"  区域: {list(self.pip_regions.keys())}")
        self._log(f"  正片: {len(center_files)}个文件")
        self._log(f"  总时长: {total_duration:.1f}秒")

        # 缓存装饰视频（4K→1080p）
        left_files = [self._cache_decoration_video(f) for f in self.pip_left_files] if self.pip_left_files else []
        right_files = [self._cache_decoration_video(f) for f in self.pip_right_files] if self.pip_right_files else []
        codec = self.codec_var.get()
        bitrate = self._get_target_bitrate(center_files[0] if center_files else "")
        outpath = os.path.join(out, out_name)

        cmd = ['ffmpeg', '-y']
        input_count = 0

        # 图片模板需要 -loop 1 才能持续产生帧
        tpl_ext = os.path.splitext(self.pip_template)[1].lower()
        if tpl_ext in ('.png', '.jpg', '.jpeg', '.bmp', '.webp', '.tiff'):
            cmd.extend(['-hwaccel', 'cuda', '-loop', '1', '-i', self.pip_template])
        else:
            cmd.extend(['-hwaccel', 'cuda', '-i', self.pip_template])
        input_count += 1

        left_idx = None
        if left_files:
            left_idx = input_count
            lf = left_files[0]
            l_dur = self._get_real_duration(lf)
            if l_dur > 0 and l_dur < total_duration:
                cmd.extend(['-stream_loop', '-1', '-t', str(total_duration)])
            cmd.extend(['-hwaccel', 'cuda', '-i', lf])
            input_count += 1

        center_start_idx = input_count
        if do_merge:
            for cf in center_files:
                cmd.extend(['-hwaccel', 'cuda', '-i', cf])
                input_count += 1
            center_input_count = len(center_files)
        else:
            cmd.extend(['-hwaccel', 'cuda', '-i', center_files[0]])
            input_count += 1
            center_input_count = 1

        right_idx = None
        if right_files:
            right_idx = input_count
            rf = right_files[0]
            r_dur = self._get_real_duration(rf)
            if r_dur > 0 and r_dur < total_duration:
                cmd.extend(['-stream_loop', '-1', '-t', str(total_duration)])
            cmd.extend(['-hwaccel', 'cuda', '-i', rf])
            input_count += 1

        filter_parts = []
        center_label = "[center_v]"

        if do_merge:
            concat_v = "".join(f"[{center_start_idx + i}:v]" for i in range(center_input_count))
            filter_parts.append(f"{concat_v}concat=n={center_input_count}:v=1[center_v]")
            for i in range(center_input_count):
                filter_parts.append(f"[{center_start_idx + i}:a]aresample=48000,aformat=channel_layouts=stereo[c{i}_a]")
            concat_a = "".join(f"[c{i}_a]" for i in range(center_input_count))
            filter_parts.append(f"{concat_a}concat=n={center_input_count}:v=0:a=1[center_a]")
        else:
            center_label = f"[{center_start_idx}:v]"

        # 获取正片实际分辨率（只调用一次）
        probe_info = self._get_video_info(center_files[0])
        src_w = probe_info.get("width", 1920)
        src_h = probe_info.get("height", 1080)

        # 获取背景模板尺寸
        tpl_info = self._get_video_info(self.pip_template)
        bg_w = tpl_info.get("width", 1920)
        bg_h = tpl_info.get("height", 1080)

        out_w, out_h = bg_w, bg_h
        if out_w % 2 != 0: out_w -= 1
        if out_h % 2 != 0: out_h -= 1

        # 判断是否需要旋转：横屏视频(w>h)放竖屏区域时需要旋转
        center_region = self.pip_regions["center"]
        cx, cy, cw, ch = center_region
        need_rotate_center = src_w > src_h and ch > cw
        center_vf = f"{center_label}" + ("transpose=2," if need_rotate_center else "") + f"scale={cw}:{ch}:force_original_aspect_ratio=decrease[center_scaled]"
        filter_parts.append(center_vf)
        filter_parts.append(f"[0:v]scale={out_w}:{out_h}[bg]")
        filter_parts.append(f"[bg][center_scaled]overlay={cx}:{cy}[out]")

        output_label = "[out]"

        # 左区域
        if left_files and left_idx is not None and "left" in self.pip_regions:
            lx, ly, lw, lh = self.pip_regions["left"]
            # 获取装饰视频分辨率
            left_info = self._get_video_info(left_files[0])
            lsrc_w = left_info.get("width", 1920)
            lsrc_h = left_info.get("height", 1080)
            need_rotate_left = lsrc_w > lsrc_h and lh > lw
            left_vf = (f"[{left_idx}:v]" + ("transpose=2," if need_rotate_left else "") +
                       f"scale={lw}:{lh}:force_original_aspect_ratio=decrease[left_scaled]")
            filter_parts.append(left_vf)
            filter_parts.append(f"{output_label}[left_scaled]overlay={lx}:{ly}[out_left]")
            output_label = "[out_left]"

        # 右区域
        if right_files and right_idx is not None and "right" in self.pip_regions:
            rx, ry, rw, rh = self.pip_regions["right"]
            right_info = self._get_video_info(right_files[0])
            rsrc_w = right_info.get("width", 1920)
            rsrc_h = right_info.get("height", 1080)
            need_rotate_right = rsrc_w > rsrc_h and rh > rw
            right_vf = (f"[{right_idx}:v]" + ("transpose=2," if need_rotate_right else "") +
                        f"scale={rw}:{rh}:force_original_aspect_ratio=decrease[right_scaled]")
            filter_parts.append(right_vf)
            filter_parts.append(f"{output_label}[right_scaled]overlay={rx}:{ry}[out_right]")
            output_label = "[out_right]"

        # 缩放到1920x1080（NVENC兼容）+ RGBA→yuv420p转换
        filter_parts.append(f"{output_label}scale=1920:1080[out_scaled]")
        filter_parts.append(f"[out_scaled]format=yuv420p[out_fmt]")
        output_label = "[out_fmt]"

        cmd.extend(['-filter_complex', ';'.join(filter_parts)])
        cmd.extend(['-map', output_label])

        if do_merge:
            cmd.extend(['-map', '[center_a]'])
        else:
            cmd.extend(['-map', f'{center_start_idx}:a?'])

        cmd.extend(self._encode_args(codec, bitrate))
        cmd.extend(['-movflags', '+faststart', '-t', str(total_duration)])
        cmd.append(outpath)

        r = self._run_ffmpeg_progress(cmd, total_duration, timeout=14400, outpath=outpath, bitrate_kbps=int(bitrate))
        if r != 0 and 'nvenc' in codec:
            self._log("❌ NVENC编码失败，请检查驱动或手动切换为软件编码")
        if r == 0:
            if hasattr(self, "_flac24_files"): self._flac24_files.append(outpath)
            self._log(f"  ✅ 完成: {out_name}")
            self._append_intro_outro(outpath)
            self._mark_processed(center_input)
        return r

    def _process_pip_segmented(self, center_files, out, out_name, do_merge, total_duration, segment_sec):
        import tempfile
        seg_dir = tempfile.mkdtemp(prefix="pip_seg_")
        self._log(f"🔪 分段处理: {total_duration/60:.0f}分钟 → 每段{segment_sec/60:.0f}分钟")

        segments = []
        current_start = 0
        remaining = total_duration
        while remaining > 0:
            seg_dur = min(segment_sec, remaining)
            segments.append((current_start, seg_dur))
            current_start += seg_dur
            remaining -= seg_dur

        self._log(f"  共 {len(segments)} 段")

        segment_files = []

        # 获取背景模板尺寸（偶数修正）
        tpl_info = self._get_video_info(self.pip_template)
        out_w = tpl_info.get("width", 1920) // 2 * 2
        out_h = tpl_info.get("height", 1080) // 2 * 2

        for si, (start, dur) in enumerate(segments):
            if self._cancel: break
            seg_name = f"seg_{si:03d}.mp4"
            seg_path = os.path.join(seg_dir, seg_name)
            self._log(f"  🔪 处理第 {si+1}/{len(segments)} 段 ({start/60:.0f}-{(start+dur)/60:.0f}分钟)")

            # 构建分段FFmpeg命令
            cmd = ['ffmpeg', '-y']
            input_count = 0

            # 图片模板需要 -loop 1
            tpl_ext = os.path.splitext(self.pip_template)[1].lower()
            if tpl_ext in ('.png', '.jpg', '.jpeg', '.bmp', '.webp', '.tiff'):
                cmd.extend(['-hwaccel', 'cuda', '-loop', '1', '-i', self.pip_template])
            else:
                cmd.extend(['-hwaccel', 'cuda', '-i', self.pip_template])
            input_count += 1

            left_files = [self._cache_decoration_video(f) for f in self.pip_left_files] if self.pip_left_files else []
            right_files = [self._cache_decoration_video(f) for f in self.pip_right_files] if self.pip_right_files else []
            left_idx = None
            if left_files:
                left_idx = input_count
                cmd.extend(['-hwaccel', 'cuda', '-stream_loop', '-1', '-t', str(dur), '-i', left_files[0]])
                input_count += 1

            center_start_idx = input_count
            for cf in center_files:
                cmd.extend(['-hwaccel', 'cuda', '-ss', str(start), '-t', str(dur), '-i', cf])
                input_count += 1
            center_input_count = len(center_files)

            right_idx = None
            if right_files:
                right_idx = input_count
                cmd.extend(['-hwaccel', 'cuda', '-stream_loop', '-1', '-t', str(dur), '-i', right_files[0]])
                input_count += 1

            filter_parts = []
            if center_input_count > 1:
                concat_v = "".join(f"[{center_start_idx + i}:v]" for i in range(center_input_count))
                filter_parts.append(f"{concat_v}concat=n={center_input_count}:v=1[center_v]")
                for i in range(center_input_count):
                    filter_parts.append(f"[{center_start_idx + i}:a]aresample=48000,aformat=channel_layouts=stereo[c{i}_a]")
                concat_a = "".join(f"[c{i}_a]" for i in range(center_input_count))
                filter_parts.append(f"{concat_a}concat=n={center_input_count}:v=0:a=1[center_a]")
                center_label = "[center_v]"
            else:
                center_label = f"[{center_start_idx}:v]"

            cx, cy, cw, ch = self.pip_regions["center"]
            probe_info = self._get_video_info(center_files[0])
            src_w = probe_info.get("width", 1920)
            src_h = probe_info.get("height", 1080)
            need_rotate_c = src_w > src_h and ch > cw
            c_vf = (f"{center_label}" + ("transpose=2," if need_rotate_c else "") +
                    f"scale={cw}:{ch}:force_original_aspect_ratio=decrease[center_scaled]")
            filter_parts.append(c_vf)
            filter_parts.append(f"[0:v]scale={out_w}:{out_h}[bg]")
            filter_parts.append(f"[bg][center_scaled]overlay={cx}:{cy}[out]")
            output_label = "[out]"

            if left_files and left_idx is not None and "left" in self.pip_regions:
                lx, ly, lw, lh = self.pip_regions["left"]
                li = self._get_video_info(left_files[0])
                need_rotate_l = li.get("width", 1920) > li.get("height", 1080) and lh > lw
                l_vf = (f"[{left_idx}:v]" + ("transpose=2," if need_rotate_l else "") +
                        f"scale={lw}:{lh}:force_original_aspect_ratio=decrease[left_scaled]")
                filter_parts.append(l_vf)
                filter_parts.append(f"{output_label}[left_scaled]overlay={lx}:{ly}[out_left]")
                output_label = "[out_left]"

            if right_files and right_idx is not None and "right" in self.pip_regions:
                rx, ry, rw, rh = self.pip_regions["right"]
                ri = self._get_video_info(right_files[0])
                need_rotate_r = ri.get("width", 1920) > ri.get("height", 1080) and rh > rw
                r_vf = (f"[{right_idx}:v]" + ("transpose=2," if need_rotate_r else "") +
                        f"scale={rw}:{rh}:force_original_aspect_ratio=decrease[right_scaled]")
                filter_parts.append(f"{output_label}[right_scaled]overlay={rx}:{ry}[out_right]")
                output_label = "[out_right]"

            codec = self.codec_var.get()
            bitrate = self._get_target_bitrate(center_files[0] if center_files else "")
            cmd.extend(['-filter_complex', ';'.join(filter_parts)])
            cmd.extend(['-map', output_label])
            if center_input_count > 1:
                cmd.extend(['-map', '[center_a]'])
            else:
                cmd.extend(['-map', f'{center_start_idx}:a?'])
            cmd.extend(self._encode_args(codec, bitrate))
            cmd.extend(['-movflags', '+faststart', '-t', str(dur)])
            cmd.append(seg_path)

            r = self._run_ffmpeg_progress(cmd, dur, timeout=14400, outpath=seg_path, bitrate_kbps=int(bitrate))
            if r != 0 and 'nvenc' in codec:
                self._log(f"    ❌ NVENC编码失败，请检查驱动或手动切换为软件编码")
            if r == 0:
                segment_files.append(seg_path)
                self._log(f"    ✅ 第{si+1}段完成")
            else:
                self._log(f"    ❌ 第{si+1}段失败")

        if segment_files and not self._cancel:
            self._merge_segments(segment_files, out, out_name)

        # 清理
        try:
            import shutil
            shutil.rmtree(seg_dir, ignore_errors=True)
        except:
            pass

    def _merge_segments(self, segment_files, out, final_name):
        import tempfile
        list_file = os.path.join(tempfile.gettempdir(), "pip_concat.txt")
        with open(list_file, 'w', encoding='utf-8') as f:
            for seg in segment_files:
                f.write(f"file '{seg.replace(chr(92), '/')}'\n")

        outpath = os.path.join(out, final_name)
        cmd = ['ffmpeg', '-y', '-fflags', '+discardcorrupt',
               '-f', 'concat', '-safe', '0', '-i', list_file,
               '-c', 'copy', '-max_muxing_queue_size', '2048', outpath]
        self._log(f"🔗 合并 {len(segment_files)} 段...")
        try:
            proc = subprocess.Popen(cmd, stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
            proc.wait(timeout=7200)
            if proc.returncode == 0:
                self._log(f"  ✅ 合并完成: {final_name}")
                self._append_intro_outro(outpath)
            else:
                self._log(f"  ❌ 合并失败")
        except Exception as e:
            self._log(f"  ❌ 合并异常: {e}")

        try:
            os.remove(list_file)
            for seg in segment_files:
                os.remove(seg)
        except:
            pass

    # ═══════════════════════════════════════
    #  横转竖处理
    # ═══════════════════════════════════════
    def _process_rotate_single(self, vpath, out, out_name=None, return_path=False):
        self._log(f"🔄 处理: {os.path.basename(vpath)}")
        self._set_status("🔄 处理中...")

        info = self._get_video_info(vpath)
        codec = self.codec_var.get()
        bitrate = self._get_target_bitrate(vpath)
        direction = self.rotate_dir.get()

        if out_name:
            name = out_name
        elif self.folder_name:
            name = f"{self.folder_name}_竖屏{self._get_output_ext()}"
        else:
            name = os.path.splitext(os.path.basename(vpath))[0] + "_竖屏.mp4"
        outpath = os.path.join(out, name)

        converted_tmp = None
        orig_vpath = vpath
        
        # 旋转时直接完成格式转换（跳过单独的 _ensure_nvenc_compatible）
        transpose = "transpose=1" if direction == "cw" else "transpose=2"
        cmd = ['ffmpeg', '-y', '-hwaccel', 'cuda', '-i', vpath,
               '-vf', f'{transpose},format=yuv420p',
               '-map', '0:v', '-map', '0:a?']
        cmd.extend(self._encode_args(codec, bitrate))
        cmd.extend(['-movflags', '+faststart'])
        cmd.append(outpath)

        dur = info.get("duration", 9999)
        r = self._run_ffmpeg_progress(cmd, dur, timeout=14400, outpath=outpath, bitrate_kbps=int(bitrate))
        if r != 0 and 'nvenc' in codec:
            self._log("❌ NVENC编码失败，请检查驱动或手动切换为软件编码")
        if r == 0:
            if hasattr(self, "_flac24_files"): self._flac24_files.append(outpath)
            self._log(f"  ✅ 完成: {name}")
            self._append_intro_outro(outpath)
            self._mark_processed(orig_vpath)
            if converted_tmp and os.path.exists(converted_tmp):
                try: os.remove(converted_tmp)
                except: pass
            return outpath if return_path else None
        else:
            self._log(f"  ❌ 失败 (code={r})")
            if converted_tmp and os.path.exists(converted_tmp):
                try: os.remove(converted_tmp)
                except: pass
            return None

    # ═══════════════════════════════════════
    #  编码参数
    # ═══════════════════════════════════════
    def _get_audio_args(self):
        """根据用户音频设置返回FFmpeg音频参数列表（所有模式通用）"""
        ac = self.audio_codec_var.get()
        ar = self.audio_sample_rate_var.get()
        ab = self.audio_bitrate_var.get()
        if ac == "copy":
            return ['-c:a', 'copy']
        elif ac == "flac":
            flac_lv = self.audio_flac_level_var.get().split('(')[0].strip()
            return ['-c:a', 'flac', '-ar', ar, '-sample_fmt', 's16', '-compression_level', flac_lv, '-strict', '-2']
        elif ac == "pcm_s24le":
            return ['-c:a', 'pcm_s24le', '-ar', ar]
        elif ac == "pcm_s16le":
            return ['-c:a', 'pcm_s16le', '-ar', ar]
        elif ac == "mp3":
            return ['-c:a', 'libmp3lame', '-b:a', f'{ab}k', '-ar', ar]
        elif ac == "opus":
            return ['-c:a', 'libopus', '-b:a', f'{ab}k', '-ar', ar]
        else:  # aac / 默认
            return ['-c:a', 'aac', '-b:a', f'{ab}k', '-ar', ar]

    def _get_output_ext(self):
        """根据音频编码返回输出容器格式：FLAC/PCM用.mkv，其他用.mp4"""
        ac = self.audio_codec_var.get()
        if ac in ('flac', 'pcm_s24le', 'pcm_s16le'):
            return '.mkv'
        return '.mp4'

    def _needs_flac24(self):
        """当前音频预设是否需要24-bit FLAC后处理"""
        return self.audio_codec_var.get() == 'flac'

    def _post_flac24(self, filepath):
        """用soundfile将视频中的音频转为真正的24-bit FLAC（覆盖原文件）"""
        try:
            import soundfile as sf
        except ImportError:
            self._log("  ⚠ soundfile未安装，跳过24-bit转换")
            return False

        ext = os.path.splitext(filepath)[1].lower()
        if ext not in ('.mkv', '.mp4', '.avi', '.flv', '.ts'):
            return False

        name = os.path.basename(filepath)
        tmpwav = filepath + ".flac24.wav"
        tmpflac = filepath + ".flac24.flac"
        tmpout = filepath + ".flac24" + ext

        try:
            # 1. 提取音频为WAV
            cmd = [self.ffmpeg, '-y', '-i', filepath, '-vn',
                   '-acodec', 'pcm_f32le', '-ar', '48000', '-ac', '2', tmpwav]
            r = subprocess.run(cmd, capture_output=True, timeout=600)
            if r.returncode != 0:
                self._log(f"  ⚠ {name}: 提取音频失败")
                return False

            # 2. 用soundfile写24-bit FLAC
            data, sr = sf.read(tmpwav, dtype='float32')
            sf.write(tmpflac, data, sr, subtype='PCM_24', format='FLAC')

            # 3. 封装回视频
            cmd = [self.ffmpeg, '-y', '-i', filepath, '-i', tmpflac,
                   '-map', '0:v', '-map', '1:a', '-c:v', 'copy', '-c:a', 'copy', tmpout]
            r = subprocess.run(cmd, capture_output=True, timeout=600)

            if r.returncode == 0 and os.path.exists(tmpout):
                os.replace(tmpout, filepath)
                self._log(f"  🎵 {name}: 24-bit FLAC ✓")
                return True
            else:
                self._log(f"  ⚠ {name}: 封装失败")
                return False
        except Exception as e:
            self._log(f"  ⚠ {name}: FLAC24转换异常: {e}")
            return False
        finally:
            for f in [tmpwav, tmpflac, tmpout]:
                try: os.remove(f)
                except: pass

    def _post_flac24_dir(self, out_dir, file_list=None):
        """对指定文件列表做24-bit FLAC后处理，不传则跳过"""
        if not self._needs_flac24():
            return
        # 只处理传入的文件列表，不扫描目录
        if not file_list:
            return
        self._log(f"🎵 24-bit FLAC后处理: {len(file_list)} 个文件...")
        ok = 0
        for fp in file_list:
            if os.path.exists(fp) and self._post_flac24(fp):
                ok += 1
        self._log(f"🎵 24-bit FLAC完成: {ok}/{len(file_list)}")

    def _encode_args(self, codec, bitrate):
        br = int(bitrate)
        preset = "p5" if self.game_mode.get() else "p1"

        if 'nvenc' in codec:
            # NVENC 硬件编码
            args = ['-pix_fmt', 'yuv420p',
                    '-c:v', codec, '-preset', preset, '-rc', 'vbr',
                    '-b:v', f'{br}k', '-maxrate', f'{int(br*1.2)}k',
                    '-bufsize', f'{int(br*2)}k']
        else:
            # 软件编码 (libx265 / libx264)
            sw_preset = 'fast' if self.game_mode.get() else 'medium'
            args = ['-pix_fmt', 'yuv420p',
                    '-c:v', codec, '-preset', sw_preset,
                    '-crf', '20', '-b:v', f'{br}k']

        # 音频编码参数（复用 _get_audio_args）
        args.extend(self._get_audio_args())

        return args
    def _log(self, msg):
        ts = time.strftime("%H:%M:%S")
        line = f"[{ts}] {msg}\n"
        print(line, end="", flush=True)
        try:
            self.root.after(0, lambda: (self.log_text.insert(tk.END, line), self.log_text.see(tk.END)))
        except:
            pass

    def _set_status(self, t):
        try:
            def _update():
                self.lbl_status.configure(text=t)
                # 同步底部状态栏
                if hasattr(self, 'bottom_status'):
                    self.bottom_status.configure(text=t)
                # 如果是处理中状态，启动加载动画
                if "处理中" in t or "正在" in t:
                    self._start_loading(self.lbl_status, t)
                else:
                    self._stop_loading(self.lbl_status, t)
            self.root.after(0, _update)
        except:
            pass

    def _update_progress(self, pct, eta_text=""):
        try:
            def _update():
                # 使用平滑动画
                self._animate_progress(min(pct, 100), duration=300)
                self.lbl_eta.configure(text=eta_text)
                # 同步底部进度栏
                if hasattr(self, 'bottom_progress'):
                    self.bottom_progress["value"] = min(pct, 100)
                if hasattr(self, 'bottom_eta'):
                    self.bottom_eta.configure(text=eta_text)
            self.root.after(0, _update)
        except:
            pass

    def _create_worker_slots(self, count):
        """创建多路并行状态槽位"""
        def _do():
            for w in self.worker_panel.winfo_children():
                w.destroy()
            self._worker_widgets = {}
            for i in range(count):
                row = tk.Frame(self.worker_panel, bg=C["card"])
                row.pack(fill=tk.X, pady=1)
                icon = tk.Label(row, text=f"⚙️ #{i+1}", font=("Microsoft YaHei UI", 8), bg=C["card"], fg=C["text"], width=6, anchor="w")
                icon.pack(side=tk.LEFT)
                name_lbl = tk.Label(row, text="等待中...", font=("Microsoft YaHei UI", 8), bg=C["card"], fg=C["text3"], width=20, anchor="w")
                name_lbl.pack(side=tk.LEFT, padx=2)
                bar = ttk.Progressbar(row, mode="determinate", maximum=100, length=120)
                bar.pack(side=tk.LEFT, padx=4, fill=tk.X, expand=True)
                eta_lbl = tk.Label(row, text="", font=("Consolas", 8), bg=C["card"], fg=C["text2"], width=12)
                eta_lbl.pack(side=tk.LEFT)
                self._worker_widgets[i] = {"frame": row, "icon": icon, "name": name_lbl, "bar": bar, "eta": eta_lbl}
        try:
            self.root.after(0, _do)
        except: pass

    def _update_worker(self, worker_id, name, pct, eta_text=""):
        """更新指定worker的状态"""
        def _do():
            w = self._worker_widgets.get(worker_id)
            if not w: return
            short_name = os.path.basename(name) if name else "..."
            if len(short_name) > 18:
                short_name = short_name[:15] + "..."
            w["name"].configure(text=short_name, fg=C["text"])
            w["bar"]["value"] = min(pct, 100)
            w["eta"].configure(text=eta_text)
            if pct >= 100:
                w["icon"].configure(text=f"✅ #{worker_id+1}")
            else:
                w["icon"].configure(text=f"⚙️ #{worker_id+1}")
        try:
            self.root.after(0, _do)
        except: pass

    def _clear_worker_slots(self):
        """清除所有worker状态槽位"""
        def _do():
            for w in self.worker_panel.winfo_children():
                w.destroy()
            self._worker_widgets = {}
        try:
            self.root.after(0, _do)
        except: pass

    def _run_ffmpeg_progress(self, cmd, total_duration, timeout=43200, outpath=None, bitrate_kbps=None):
        cmd_str = ' '.join(cmd)
        if len(cmd_str) > 500:
            cmd_preview = cmd_str[:200] + ' ... ' + cmd_str[-200:]
        else:
            cmd_preview = cmd_str
        self._log(f"📋 CMD: {cmd_preview}")

        self._encode_start_time = time.time()
        self._update_progress(0, "编码中...")

        expected_bytes = 0
        if bitrate_kbps and total_duration:
            expected_bytes = bitrate_kbps * 1000 / 8 * total_duration * 0.8

        _running = [True]
        _last_size = [0]
        _last_time = [time.time()]
        def _tick():
            try:
                while _running[0]:
                    elapsed = time.time() - self._encode_start_time
                    em, es = divmod(int(elapsed), 60)
                    eh, em = divmod(em, 60)
                    size_info = ""
                    pct = 0
                    if outpath and expected_bytes > 0 and os.path.exists(outpath):
                        try:
                            cur_size = os.path.getsize(outpath)
                            pct = min(cur_size / expected_bytes * 100, 99)
                            dt = time.time() - _last_time[0]
                            if dt > 2:
                                rate = (cur_size - _last_size[0]) / dt
                                _last_size[0] = cur_size
                                _last_time[0] = time.time()
                                if rate > 0:
                                    remaining = (expected_bytes - cur_size) / rate
                                    rm, rs = divmod(int(remaining), 60)
                                    rh, rm = divmod(rm, 60)
                                    size_info = f" | 📦 {cur_size/1048576:.0f}MB → {expected_bytes/1048576:.0f}MB | ⏳ {rh}h{rm:02d}m{rs:02d}s"
                                else:
                                    size_info = f" | 📦 {cur_size/1048576:.0f}MB"
                            elif os.path.exists(outpath):
                                cur_size = os.path.getsize(outpath)
                                size_info = f" | 📦 {cur_size/1048576:.0f}MB"
                        except:
                            pass
                    elif outpath and os.path.exists(outpath):
                        try:
                            cur_size = os.path.getsize(outpath)
                            size_info = f" | 📦 {cur_size/1048576:.0f}MB"
                        except:
                            pass
                    self._update_progress(pct, f"⏱ {eh:02d}:{em:02d}:{es:02d}{size_info}")
                    time.sleep(3)
            except Exception:
                pass

        ticker = threading.Thread(target=_tick, daemon=True)
        ticker.start()

        try:
            self._current_proc = subprocess.Popen(cmd, stdout=subprocess.DEVNULL, stderr=subprocess.PIPE)
            stderr_chunks = []
            def _read_stderr():
                try:
                    while True:
                        chunk = self._current_proc.stderr.read(4096)
                        if not chunk: break
                        stderr_chunks.append(chunk)
                except:
                    pass
            stderr_thread = threading.Thread(target=_read_stderr, daemon=True)
            stderr_thread.start()

            while self._current_proc.poll() is None:
                if self._cancel:
                    self._current_proc.kill()
                    self._log("⏹ 已终止ffmpeg进程")
                    break
                time.sleep(0.1)

            if not self._cancel:
                self._current_proc.wait(timeout=timeout)
            stderr_thread.join(timeout=5)
            stderr_data = b''.join(stderr_chunks)
            returncode = self._current_proc.returncode
            if returncode != 0 and stderr_data:
                err_text = stderr_data.decode('utf-8', errors='replace')[-2000:]
                self._log(f"❌ ffmpeg错误:\n{err_text}")
        except subprocess.TimeoutExpired:
            self._log("❌ 超时终止")
            try: self._current_proc.kill()
            except: pass
            returncode = 1
        except Exception as e:
            self._log(f"❌ 错误: {e}")
            returncode = 1
        finally:
            self._current_proc = None

        _running[0] = False
        ticker.join(timeout=5)

        elapsed = time.time() - self._encode_start_time
        final_info = ""
        if outpath and os.path.exists(outpath):
            try:
                final_mb = os.path.getsize(outpath) / 1048576
                final_info = f" | 📦 {final_mb:.1f}MB"
            except:
                pass

        if returncode == 0:
            self._update_progress(100, f"✅ {elapsed:.1f}s{final_info}")
        else:
            self._update_progress(0, "❌ 失败")

        return returncode

    # ═══════════════════════════════════════
    #  片头片尾
    # ═══════════════════════════════════════
    def _select_intro(self):
        p = filedialog.askopenfilename(filetypes=[("视频", "*.mp4 *.mkv *.avi *.flv *.ts")])
        if p:
            self.intro_video = p
            self._configure_label(self.intro_label, text=os.path.basename(p), fg=C["text"])
            self._save_config()

    def _select_outro(self):
        p = filedialog.askopenfilename(filetypes=[("视频", "*.mp4 *.mkv *.avi *.flv *.ts")])
        if p:
            self.outro_video = p
            self._configure_label(self.outro_label, text=os.path.basename(p), fg=C["text"])
            self._save_config()

    def _clear_intro_outro(self, which):
        if which == "intro":
            self.intro_video = None
            self._configure_label(self.intro_label, text="无", fg=C["text3"])
        else:
            self.outro_video = None
            self._configure_label(self.outro_label, text="无", fg=C["text3"])
        self._save_config()

    def _detect_video_codec(self, video_path):
        """检测视频的编码格式，返回ffmpeg编码器名、像素格式、帧率、timebase"""
        try:
            ffprobe = self.ffmpeg.replace("ffmpeg", "ffprobe") if "ffmpeg" in self.ffmpeg else "ffprobe"
            r = subprocess.run(
                [ffprobe, "-v", "error", "-select_streams", "v:0",
                 "-show_entries", "stream=codec_name,pix_fmt,r_frame_rate,time_base",
                 "-of", "json", video_path],
                capture_output=True, text=True, errors="replace", timeout=10
            )
            if r.returncode != 0:
                return "hevc_nvenc", "yuv420p", "25", "1/90000"
            data = json.loads(r.stdout)
            streams = data.get("streams", [])
            if not streams:
                return "hevc_nvenc", "yuv420p", "25", "1/90000"
            s = streams[0]
            codec_name = s.get("codec_name", "h264")
            pix_fmt = s.get("pix_fmt", "yuv420p")
            time_base = s.get("time_base", "1/90000")
            fps = "25"
            if s.get("r_frame_rate"):
                try:
                    num, den = s["r_frame_rate"].split("/")
                    fps = f"{int(num)/int(den):.2f}" if int(den) > 0 else "25"
                except:
                    fps = "25"
            # codec_name -> ffmpeg编码器名
            codec_map = {
                "h264": "hevc_nvenc", "hevc": "hevc_nvenc",
                "h265": "hevc_nvenc", "vp9": "hevc_nvenc",
                "av1": "hevc_nvenc",
            }
            vcodec = codec_map.get(codec_name, "hevc_nvenc")
            return vcodec, pix_fmt, fps, time_base
        except:
            return "hevc_nvenc", "yuv420p", "25", "1/90000"

    def _get_intro_outro_cache_path(self, source_path, vcodec, tw, th, fps, pix_fmt, time_base="1/90000"):
        """生成片头/片尾重编码缓存路径（基于MD5）"""
        import hashlib
        key = f"{source_path}|{vcodec}|{tw}x{th}|{fps}|{pix_fmt}|{time_base}"
        h = hashlib.md5(key.encode()).hexdigest()[:12]
        ext = os.path.splitext(source_path)[1]
        cache_dir = os.path.join(os.path.dirname(os.path.abspath(__file__)), ".intro_outro_cache")
        os.makedirs(cache_dir, exist_ok=True)
        return os.path.join(cache_dir, f"intro_outro_{h}{ext}")

    def _get_cached_intro_outro(self, source_path, vcodec, tw, th, fps, pix_fmt, time_base="1/90000"):
        """检查缓存是否存在且有效"""
        cache_path = self._get_intro_outro_cache_path(source_path, vcodec, tw, th, fps, pix_fmt, time_base)
        if os.path.exists(cache_path) and os.path.getsize(cache_path) > 0:
            if os.path.getmtime(cache_path) >= os.path.getmtime(source_path):
                return cache_path
        return None

    def _append_intro_outro(self, video_path):
        """添加片头片尾（统一timebase后用concat demuxer拼接）"""
        if not self.intro_video and not self.outro_video:
            return
        try:
            import tempfile
            # 检测正片参数（含timebase）
            _det_vcodec, main_pix_fmt, main_fps, main_tb = self._detect_video_codec(video_path)
            main_info = self._get_video_info(video_path)
            tw = main_info.get("width", 1920)
            th = main_info.get("height", 1080)
            main_dur = main_info.get("duration", 0)
            # 用用户选择的编码器（支持硬件加速），而非检测到的编码器
            main_vcodec = self.codec_var.get()
            # timebase分子/分母
            tb_num, tb_den = main_tb.split("/")
            self._log(f"  🔍 正片: {main_vcodec} {tw}x{th} {main_fps}fps TB={main_tb}")

            # 重编码片头片尾匹配正片参数（带缓存，含timebase）
            clean_parts = []
            for p in ([self.intro_video] if self.intro_video else []) + [video_path] + ([self.outro_video] if self.outro_video else []):
                is_main = (p == video_path)
                if is_main:
                    clean_parts.append(p)
                    continue
                # 检查缓存
                cached = self._get_cached_intro_outro(p, main_vcodec, tw, th, main_fps, main_pix_fmt, main_tb)
                if cached:
                    self._log(f"  📦 使用缓存: {os.path.basename(p)}")
                    clean_parts.append(cached)
                    continue
                # 重编码：匹配帧率 + timebase + 分辨率 + 编码
                cache_p = self._get_intro_outro_cache_path(p, main_vcodec, tw, th, main_fps, main_pix_fmt, main_tb)
                # 音频编码参数（使用用户设置）
                ac = self.audio_codec_var.get()
                ar = self.audio_sample_rate_var.get()
                if ac == "flac":
                    flac_lv = self.audio_flac_level_var.get().split('(')[0].strip()
                    a_args = ['-c:a', 'flac', '-ar', ar, '-sample_fmt', 's32', '-compression_level', flac_lv, '-strict', '-2']
                elif ac == "copy":
                    a_args = ['-c:a', 'copy']
                else:
                    ab = self.audio_bitrate_var.get()
                    a_args = ['-c:a', ac, '-b:a', f'{ab}k', '-ar', ar]
                remux_cmd = [self.ffmpeg, '-y', '-hwaccel', 'cuda',
                             '-i', p,
                             '-map', '0:v:0', '-map', '0:a:0',
                             '-vf', f'fps={main_fps},scale={tw}:{th}:force_original_aspect_ratio=decrease,pad={tw}:{th}:(ow-iw)/2:(oh-ih)/2,setsar=1',
                             '-c:v', main_vcodec, '-pix_fmt', main_pix_fmt,
                             '-video_track_timescale', tb_den,
                             *a_args,
                             '-avoid_negative_ts', 'make_zero',
                             '-movflags', '+faststart', cache_p]
                self._log(f"  🔄 重编码: {os.path.basename(p)} (匹配 TB={main_tb})")
                r = subprocess.run(remux_cmd, capture_output=True, timeout=600)
                if r.returncode == 0 and os.path.exists(cache_p):
                    clean_parts.append(cache_p)
                else:
                    self._log(f"  ⚠️ 重编码失败，使用原文件")
                    clean_parts.append(p)

            # 用concat demuxer + -c copy 快速拼接（timebase已统一）
            list_file = os.path.join(tempfile.gettempdir(), "intro_outro_concat.txt")
            with open(list_file, 'w', encoding='utf-8') as f:
                for p in clean_parts:
                    f.write(f"file '{p.replace(chr(92), '/')}'\n")

            temp_out = video_path + ".tmp.mp4"
            cmd = [self.ffmpeg, '-y', '-fflags', '+discardcorrupt',
                   '-f', 'concat', '-safe', '0', '-i', list_file,
                   '-c', 'copy', '-avoid_negative_ts', 'make_zero',
                   '-max_muxing_queue_size', '2048',
                   '-movflags', '+faststart', temp_out]
            self._log(f"  🔗 拼接 {len(clean_parts)} 段...")
            try:
                proc = subprocess.Popen(cmd, stdout=subprocess.DEVNULL, stderr=subprocess.PIPE)
                _, stderr = proc.communicate(timeout=3600)
                r = proc.returncode
                if r != 0:
                    err_msg = stderr.decode('utf-8', errors='replace')[-200:] if stderr else ''
                    self._log(f"  ❌ 拼接失败: {err_msg}")
            except:
                r = 1
            if r == 0:
                os.replace(temp_out, video_path)
                final_dur = self._get_video_info(video_path).get("duration", 0)
                self._log(f"  🎬 片头片尾已添加 (期望:{(main_dur+sum(self._get_video_info(p).get('duration',0) for p in clean_parts if p!=video_path))/60:.1f}分钟 → 实际:{final_dur/60:.1f}分钟)")

                # 重编码音频为用户选择的格式（concat -c copy 不会改变音频编码）
                ac = self.audio_codec_var.get()
                if ac != "copy":
                    self._log(f"  🎵 重编码音频 → {ac.upper()}...")
                    reaudio_tmp = video_path + ".reaudio" + self._get_output_ext()
                    reaudio_cmd = [self.ffmpeg, '-y', '-hwaccel', 'cuda', '-i', video_path,
                                   '-c:v', 'copy', *self._get_audio_args()]
                    if self._get_output_ext() == '.mp4':
                        reaudio_cmd.extend(['-movflags', '+faststart'])
                    reaudio_cmd.append(reaudio_tmp)
                    r_audio = subprocess.run(reaudio_cmd, capture_output=True, timeout=3600)
                    if r_audio.returncode == 0 and os.path.exists(reaudio_tmp):
                        os.replace(reaudio_tmp, video_path)
                        self._log(f"  ✅ 音频已重编码为 {ac.upper()}")
                    else:
                        err = r_audio.stderr.decode('utf-8', errors='replace')[-200:] if r_audio.stderr else ''
                        self._log(f"  ⚠️ 音频重编码失败，保留原始音频: {err}")
                        try: os.remove(reaudio_tmp)
                        except: pass
            else:
                try: os.remove(temp_out)
                except: pass
            # 清理临时文件
            for p in clean_parts:
                if p != video_path and os.path.exists(p) and tempfile.gettempdir() in p:
                    try: os.remove(p)
                    except: pass
            try: os.remove(list_file)
            except: pass
        except Exception as e:
            self._log(f"  ⚠️ 片头片尾添加失败: {e}")

    def _cache_decoration_video(self, video_path):
        """将装饰视频预处理为1080p缓存版本，避免每次处理都解码4K"""
        if not video_path or not os.path.exists(video_path):
            return video_path
        info = self._get_video_info(video_path)
        w = info.get("width", 0)
        h = info.get("height", 0)
        if w <= 1920 and h <= 1080:
            return video_path
        cache_dir = os.path.join(os.path.dirname(video_path), ".cache_1080p")
        os.makedirs(cache_dir, exist_ok=True)
        basename = os.path.splitext(os.path.basename(video_path))[0]
        cache_path = os.path.join(cache_dir, f"{basename}_1080p.mp4")
        if os.path.exists(cache_path):
            if os.path.getmtime(cache_path) >= os.path.getmtime(video_path):
                self._log(f"  📦 使用缓存装饰: {basename}_1080p.mp4")
                return cache_path
        self._log(f"  🔄 预处理装饰视频 {w}x{h} -> 1080p...")
        # 优先用NVENC（快10x），fallback到libx264
        # 注意：不用pad滤镜（在复杂filtergraph中会触发bug）
        if self.gpu:
            cmd = [
                'ffmpeg', '-y', '-hwaccel', 'cuda',
                '-i', video_path,
                '-vf', 'scale=1920:1080:force_original_aspect_ratio=decrease,'
                       'format=yuv420p',
                '-c:v', 'hevc_nvenc', '-preset', 'p5', '-rc', 'vbr', '-b:v', '8000k',
                *self._get_audio_args(), '-movflags', '+faststart',
                cache_path
            ]
        else:
            cmd = [
                'ffmpeg', '-y',
                '-i', video_path,
                '-vf', 'scale=1920:1080:force_original_aspect_ratio=decrease,format=yuv420p',
                '-c:v', 'libx264', '-preset', 'fast', '-crf', '20',
                *self._get_audio_args(), '-movflags', '+faststart',
                cache_path
            ]
        try:
            proc = subprocess.Popen(cmd, stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
            proc.wait(timeout=3600)
            if proc.returncode != 0 and self.gpu:
                self._log(f"  ❌ NVENC缓存失败，请检查驱动或手动切换为软件编码")
            if os.path.exists(cache_path) and os.path.getsize(cache_path) > 0:
                self._log(f"  ✅ 缓存完成: {basename}_1080p.mp4")
                return cache_path
        except Exception as e:
            self._log(f"  ⚠️ 缓存失败: {e}")
        return video_path

    # _get_cached_video 已合并到 _cache_decoration_video

    def _apply_preset(self, event=None):
        """应用编码预设"""
        name = self.preset_var.get()
        preset = self._presets.get(name, {})
        if not preset:
            return
        codec = preset.get("codec", "")
        bitrate = preset.get("bitrate", "")
        if codec:
            self.codec_var.set(codec)
        if bitrate:
            self.bitrate_var.set(bitrate)
        self._log(f"\U0001f4cb 应用预设: {name} \u2192 {codec} {bitrate}kbps")
        self._update_cmd_preview()

    def _apply_audio_preset(self, event=None):
        """应用音频预设"""
        name = self.audio_preset_var.get()
        preset = self._audio_presets.get(name, {})
        if not preset:
            return
        codec = preset.get("codec", "")
        sr = preset.get("sr", "")
        bd = preset.get("bd", "")
        br = preset.get("br", "")
        cl = preset.get("cl", "")
        if codec:
            self.audio_codec_var.set(codec)
        if sr:
            self.audio_sample_rate_var.set(sr)
        if bd:
            self.audio_bit_depth_var.set(bd)
        if br:
            self.audio_bitrate_var.set(br)
        if cl:
            self.audio_flac_level_var.set(cl)
        ext = self._get_output_ext()
        self._log(f"♪ 应用音频预设: {name} → 输出格式: {ext}")
        self._update_cmd_preview()

    def _update_cmd_preview(self):
        """更新命令预览"""
        if not hasattr(self, "cmd_preview"):
            return
        codec = self.codec_var.get()
        if self.bitrate_mode.get() == "percent":
            bitrate = f"源码率{self.bitrate_percent.get()}%"
        else:
            bitrate = f"{self.bitrate_var.get()}kbps"
        mode = self.mode_var.get()
        mode_names = {"frame": "套框", "pip": "画中画", "rotate": "横转竖", "pipeline": "流水线",
                      "套框": "套框", "画中画": "画中画", "横转竖": "横转竖", "流水线": "流水线",
                      "帧修复": "帧修复", "片头片尾": "片头片尾", "分割": "分割", "合并": "合并"}
        mode_name = mode_names.get(mode, mode)
        preview = f"# 模式: {mode_name} | 编码: {codec} | 码率: {bitrate}kbps\n"
        preview += f"# 输出: {self.out_dir.get()}\n"
        unset = "(未设置)"
        if mode in ("pip", "画中画"):
            tpl = self.pip_template or unset
            regions = ", ".join(self.pip_regions.keys()) if self.pip_regions else unset
            preview += f"# 模板: {tpl}\n"
            preview += f"# 区域: {regions}"
        elif mode in ("frame", "套框"):
            tpl = self.frame_template or unset
            preview += f"# 模板: {tpl}\n"
            preview += f"# ROI: {self.frame_roi}"
        elif mode in ("rotate", "横转竖"):
            preview += "# 方向: 左旋转90° (counter-clockwise)"
        self.cmd_preview.configure(state=tk.NORMAL)
        self.cmd_preview.delete("1.0", tk.END)
        self.cmd_preview.insert("1.0", preview)
        self.cmd_preview.configure(state=tk.DISABLED)

    def _toggle_merge(self):
        state = "normal" if self.merge_var.get() and self.merge_mode.get() == "count" else "disabled"
        self.merge_count_spin.configure(state=state)

    # ═══════════════════════════════════════
    #  合并视频
    # ═══════════════════════════════════════
    # ═══════════════════════════════════════
    #  合并后修复重复视频流
    # ═══════════════════════════════════════
    def _fix_merged_streams(self, video_path):
        """检测并修复合并后的文件（重复视频流 或 损坏的视频时长）"""
        try:
            ffprobe = self.ffmpeg.replace("ffmpeg", "ffprobe") if "ffmpeg" in self.ffmpeg else "ffprobe"
            r = subprocess.run(
                [ffprobe, "-v", "quiet", "-print_format", "json", "-show_streams", video_path],
                capture_output=True, text=True, errors="replace", timeout=30
            )
            if r.returncode != 0: return
            streams = json.loads(r.stdout).get("streams", [])
            video_streams = [s for s in streams if s.get("codec_type") == "video"]
            audio_streams = [s for s in streams if s.get("codec_type") == "audio"]

            need_fix = False
            # 情况1: 多个视频流
            if len(video_streams) > 1:
                self._log(f"  ⚠️ 检测到 {len(video_streams)} 个视频流，修复中...")
                need_fix = True
            # 情况2: 视频时长远大于音频时长（>2倍）
            elif video_streams and audio_streams:
                v_dur = float(video_streams[0].get("duration", 0))
                a_dur = float(audio_streams[0].get("duration", 0))
                if v_dur > 0 and a_dur > 0 and v_dur > a_dur * 2:
                    self._log(f"  ⚠️ 视频流时长异常({v_dur:.0f}s vs 音频{a_dur:.0f}s)，重新编码修复...")
                    need_fix = True

            if not need_fix: return

            # 重新编码修复：提取第一个视频流+所有音频流，用NVENC重新编码
            fixed = video_path + ".fixed.mp4"
            self._log(f"  🔧 重新编码修复中（⏳ 请稍候）...")
            cmd = ["ffmpeg", "-y", "-hwaccel", "cuda", "-i", video_path,
                   "-map", "0:v:0", "-map", "0:a?",
                   "-c:v", "hevc_nvenc", "-preset", "p1", "-rc", "vbr", "-b:v", "6000k",
                   "-pix_fmt", "yuv420p",
                   "-c:a", "copy", "-movflags", "+faststart", fixed]
            proc = subprocess.Popen(cmd, stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
            # 后台线程显示修复进度（百分比+ETA）
            src_size = os.path.getsize(video_path) if os.path.exists(video_path) else 0
            _fix_done = [False]
            _fix_start = [time.time()]
            def _fix_tick():
                for _ in range(120):
                    if _fix_done[0]: break
                    time.sleep(15)
                    if os.path.exists(fixed):
                        cur = os.path.getsize(fixed)
                        pct = min(cur / src_size * 100, 99) if src_size > 0 else 0
                        elapsed = time.time() - _fix_start[0]
                        if pct > 1 and elapsed > 5:
                            eta = elapsed / pct * (100 - pct)
                            em, es = divmod(int(eta), 60)
                            eta_str = f" ETA {em}m{es:02d}s"
                        else:
                            eta_str = ""
                        self._log(f"  🔧 修复中... {cur/1048576:.0f}MB ({pct:.0f}%){eta_str}")
            ft = threading.Thread(target=_fix_tick, daemon=True)
            ft.start()
            try:
                proc.wait(timeout=7200)
            except:
                proc.kill()
            finally:
                _fix_done[0] = True
            if proc.returncode == 0:
                os.replace(fixed, video_path)
                self._log(f"  ✅ 修复完成")
            else:
                try: os.remove(fixed)
                except: pass
                self._log(f"  ⚠️ 修复失败，继续使用原文件")
        except Exception as e:
            self._log(f"  ⚠️ 流检测失败: {e}")

    def _quick_concat(self, video_list, out_path):
        """快速合并处理后的视频（-c copy）"""
        import tempfile
        list_file = os.path.join(tempfile.gettempdir(), "quick_concat.txt")
        with open(list_file, 'w', encoding='utf-8') as f:
            for v in video_list:
                f.write("file '" + v.replace("\\", "/") + "'\n")
        cmd = ['ffmpeg', '-y', '-fflags', '+discardcorrupt', '-f', 'concat', '-safe', '0', '-i', list_file, '-c', 'copy', '-movflags', '+faststart', out_path]
        self._log(f"  🔗 快速合并 {len(video_list)} 个视频...")
        try:
            proc = subprocess.Popen(cmd, stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
            start_time = time.time()
            while proc.poll() is None:
                time.sleep(10)
                elapsed = time.time() - start_time
                if elapsed > 7200:  # 2小时超时
                    proc.kill()
                    self._log(f"  ❌ 合并超时 (2小时)")
                    break
                if os.path.exists(out_path):
                    size_mb = os.path.getsize(out_path) / 1024 / 1024
                    speed = size_mb / elapsed if elapsed > 0 else 0
                    eta = (size_mb / speed - elapsed) if speed > 0 else 0
                    eta_str = f"{int(eta//60)}m{int(eta%60)}s" if eta > 0 else "..."
                    self._log(f"  ⏳ 合并中... {int(size_mb)}MB (速度 {speed:.0f}MB/s, ETA {eta_str})")
            if proc.returncode != 0:
                self._log(f"  ❌ 合并失败 (返回码 {proc.returncode})")
            else:
                self._log(f"  ✅ 合并完成: {os.path.basename(out_path)}")
        except Exception as e:
            self._log(f"  ❌ 合并失败: {e}")
        finally:
            try: os.remove(list_file)
            except: pass

    def _merge_videos(self, video_list, out_dir):
        if len(video_list) <= 1:
            return video_list

        count = self.merge_count.get()
        merged_files = []

        for i in range(0, len(video_list), count):
            group = video_list[i:i+count]
            if len(group) == 1:
                merged_files.append(group[0])
                continue

            import tempfile
            list_file = os.path.join(tempfile.gettempdir(), f"concat_{i}.txt")
            with open(list_file, 'w', encoding='utf-8') as f:
                for v in group:
                    f.write("file '" + v.replace("\\", "/") + "'\n")

            out_name = f"merged_{i//count + 1:03d}.mp4"
            outpath = os.path.join(out_dir, out_name)
            cmd = ['ffmpeg', '-y', '-fflags', '+discardcorrupt',
                   '-f', 'concat', '-safe', '0', '-i', list_file,
                   '-c', 'copy', '-movflags', '+faststart', outpath]
            self._log(f"🔗 合并 {len(group)} 个视频 (⏳ 请稍候)...")
            # DEVNULL: 不捕获输出，彻底避免管道死锁
            # 计算预期总大小
            expected_bytes = sum(os.path.getsize(v) for v in group if os.path.exists(v))
            # 后台线程：显示合并进度（百分比+ETA）
            _merge_done = [False]
            _merge_start = [time.time()]
            def _merge_tick():
                for _ in range(120):  # 最多等120分钟
                    if _merge_done[0]: break
                    time.sleep(10)
                    if os.path.exists(outpath):
                        cur = os.path.getsize(outpath)
                        pct = min(cur / expected_bytes * 100, 99) if expected_bytes > 0 else 0
                        elapsed = time.time() - _merge_start[0]
                        if pct > 1 and elapsed > 5:
                            eta = elapsed / pct * (100 - pct)
                            em, es = divmod(int(eta), 60)
                            eh, em = divmod(em, 60)
                            eta_str = f" ETA {eh}h{em:02d}m{es:02d}s" if eh > 0 else f" ETA {em}m{es:02d}s"
                        else:
                            eta_str = ""
                        self._log(f"  ⏳ 合并中... {cur/1048576:.0f}MB / {expected_bytes/1048576:.0f}MB ({pct:.0f}%){eta_str}")
            mt = threading.Thread(target=_merge_tick, daemon=True)
            mt.start()
            try:
                proc = subprocess.Popen(cmd, stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
                proc.wait(timeout=7200)
                r = proc.returncode
            except subprocess.TimeoutExpired:
                proc.kill()
                r = 1
                self._log("  ❌ 合并超时")
            except Exception as e:
                r = 1
                self._log(f"  ❌ 合并异常: {e}")
            finally:
                _merge_done[0] = True

            if r == 0:
                # 合并后自动检测并修复重复视频流
                self._fix_merged_streams(outpath)
                merged_files.append(outpath)
                self._log(f"  ✅ 合并完成: {out_name}")
            else:
                merged_files.extend(group)

            try: os.remove(list_file)
            except: pass

        return merged_files

    # ═══════════════════════════════════════
    #  配置保存/加载
    # ═══════════════════════════════════════
    def _save_config(self):
        cfg = {
            # 统一视频列表
            "videos": self.videos,
            "folder_groups": self.folder_groups,
            "folder_name": self.folder_name,
            # 套框
            "frame_template": self.frame_template,
            "frame_roi": self.frame_roi,
            "frame_rotation": getattr(self, 'frame_rotation', 0),
            # 画中画
            "pip_template": self.pip_template,
            "pip_regions": self.pip_regions,
            "pip_left_files": self.pip_left_files,
            "pip_right_files": self.pip_right_files,
            # 横转竖
            "rotate_dir": self.rotate_dir.get() if hasattr(self, 'rotate_dir') else "cw",
            # 通用
            "codec": self.codec_var.get(),
            "bitrate": self.bitrate_var.get(),
            "merge_count": self.merge_count.get(),
            "merge": self.merge_var.get(),
            "output_dir": self.out_dir.get(),
            "game_mode": self.game_mode.get(),
            "intro_video": self.intro_video,
            "outro_video": self.outro_video,
            "processed_videos": list(self.processed_videos),
            # 码率模式
            "bitrate_mode": self.bitrate_mode.get(),
            "bitrate_percent": self.bitrate_percent.get(),
            # 分割设置
            "split_mode": self.split_mode.get(),
            "split_duration": self.split_duration.get(),
            "split_size": self.split_size.get(),
            "split_segments": self.split_segments.get(),
            # 流水线（新版本：保存步骤顺序和启用状态）
            "pipe_steps": [{"id": s["id"], "enabled": s["var"].get()} for s in self.pipe_steps] if hasattr(self, 'pipe_steps') else [],
        }
        try:
            with open(self._config_path, "w", encoding="utf-8") as f:
                json.dump(cfg, f, ensure_ascii=False, indent=2)
            print(f"[配置] 已保存到 {self._config_path}", flush=True)
        except Exception as e:
            print(f"[配置] 保存失败: {e}", flush=True)

    def _load_config(self):
        if not os.path.exists(self._config_path):
            print("[配置] 无历史配置，使用默认值", flush=True)
            return
        try:
            with open(self._config_path, "r", encoding="utf-8") as f:
                cfg = json.load(f)

            def win_path(p):
                return p.replace("/", "\\") if p else p

            # 统一视频列表（兼容旧格式）
            if cfg.get("videos"):
                self.videos = [win_path(f) for f in cfg["videos"] if os.path.exists(win_path(f))]
            elif cfg.get("frame_videos"):
                # 旧格式兼容
                self.videos = [win_path(f) for f in cfg["frame_videos"] if os.path.exists(win_path(f))]

            if cfg.get("folder_groups"):
                self.folder_groups = cfg["folder_groups"]
            elif cfg.get("frame_folder_groups"):
                self.folder_groups = cfg["frame_folder_groups"]
            elif cfg.get("center_folder_groups"):
                self.folder_groups = cfg["center_folder_groups"]
            elif cfg.get("rotate_folder_groups"):
                self.folder_groups = cfg["rotate_folder_groups"]

            self.folder_name = cfg.get("folder_name") or cfg.get("frame_folder_name") or cfg.get("pip_folder_name")

            # 套框
            tpl = win_path(cfg.get("frame_template"))
            if tpl and os.path.exists(tpl):
                self.frame_template = tpl
            if cfg.get("frame_roi"):
                self.frame_roi = tuple(cfg["frame_roi"])
            self.frame_rotation = cfg.get("frame_rotation", 0)

            # 画中画
            pip_tpl = win_path(cfg.get("pip_template"))
            if pip_tpl and os.path.exists(pip_tpl):
                self.pip_template = pip_tpl
            if cfg.get("pip_regions"):
                self.pip_regions = {k: tuple(v) for k, v in cfg["pip_regions"].items()}
            if cfg.get("pip_left_files"):
                self.pip_left_files = [win_path(f) for f in cfg["pip_left_files"] if os.path.exists(win_path(f))]
            if cfg.get("pip_right_files"):
                self.pip_right_files = [win_path(f) for f in cfg["pip_right_files"] if os.path.exists(win_path(f))]
            # 兼容旧格式
            if cfg.get("pip_lists") and not cfg.get("pip_left_files"):
                pl = cfg["pip_lists"]
                if "left" in pl and isinstance(pl["left"], dict) and "files" in pl["left"]:
                    self.pip_left_files = [win_path(f) for f in pl["left"]["files"] if os.path.exists(win_path(f))]
                if "right" in pl and isinstance(pl["right"], dict) and "files" in pl["right"]:
                    self.pip_right_files = [win_path(f) for f in pl["right"]["files"] if os.path.exists(win_path(f))]

            # 片头片尾
            intro = win_path(cfg.get("intro_video"))
            if intro and os.path.exists(intro):
                self.intro_video = intro
                if hasattr(self, 'intro_label'):
                    self._configure_label(self.intro_label, text=os.path.basename(intro), fg=C["text"])
            outro = win_path(cfg.get("outro_video"))
            if outro and os.path.exists(outro):
                self.outro_video = outro
                if hasattr(self, 'outro_label'):
                    self._configure_label(self.outro_label, text=os.path.basename(outro), fg=C["text"])

            # 码率模式
            if cfg.get("bitrate_mode"): self.bitrate_mode.set(cfg["bitrate_mode"])
            if cfg.get("bitrate_percent"): self.bitrate_percent.set(cfg["bitrate_percent"])
            # 分割设置
            if cfg.get("split_mode"): self.split_mode.set(cfg["split_mode"])
            if cfg.get("split_duration"): self.split_duration.set(cfg["split_duration"])
            if cfg.get("split_size"): self.split_size.set(cfg["split_size"])
            if cfg.get("split_segments"): self.split_segments.set(cfg["split_segments"])

            # 已处理标记
            if cfg.get("processed_videos"):
                self.processed_videos = set(cfg["processed_videos"])
                # 恢复listbox显示
                for vpath in self.processed_videos:
                    if vpath in self.videos:
                        idx = self.videos.index(vpath)
                        if hasattr(self, 'video_listbox'):
                            try: self.video_listbox.itemconfigure(idx, fg=C["text3"])
                            except: pass

            # 通用设置
            if cfg.get("codec"): self.codec_var.set(cfg["codec"])
            if cfg.get("bitrate"): self.bitrate_var.set(cfg["bitrate"])
            if "merge_count" in cfg: self.merge_count.set(cfg["merge_count"])
            if "merge" in cfg:
                self.merge_var.set(cfg["merge"])
                self._toggle_merge()
            if cfg.get("output_dir"): self.out_dir.set(win_path(cfg["output_dir"]))
            if "game_mode" in cfg: self.game_mode.set(cfg["game_mode"])
            if "rotate_dir" in cfg and hasattr(self, 'rotate_dir'): self.rotate_dir.set(cfg["rotate_dir"])

            # 流水线（新版本：加载步骤顺序和启用状态）
            if not hasattr(self, 'pipe_steps'):
                default_steps = [
                    {"id": "rotate", "name": "横转竖", "icon": "🔄", "var": tk.BooleanVar(value=False)},
                    {"id": "frame", "name": "视频套框", "icon": "🖼", "var": tk.BooleanVar(value=False)},
                    {"id": "pip", "name": "画中画", "icon": "📺", "var": tk.BooleanVar(value=False)},
                    {"id": "sr", "name": "超分辨率", "icon": "🔍", "var": tk.BooleanVar(value=False)},
                    {"id": "split", "name": "视频分割", "icon": "✂", "var": tk.BooleanVar(value=False)},
                    {"id": "merge", "name": "视频合并", "icon": "🔗", "var": tk.BooleanVar(value=False)},
                    {"id": "intro", "name": "片头片尾", "icon": "🎬", "var": tk.BooleanVar(value=False)},
                    {"id": "fix", "name": "帧修复", "icon": "🔧", "var": tk.BooleanVar(value=False)},
                ]
                saved_steps = cfg.get("pipe_steps", [])
                if saved_steps:
                    # 按保存的顺序恢复步骤
                    self.pipe_steps = []
                    for saved in saved_steps:
                        for default in default_steps:
                            if default["id"] == saved["id"]:
                                default["var"].set(saved.get("enabled", False))
                                self.pipe_steps.append(default)
                                break
                    # 添加未保存的步骤（新功能）
                    saved_ids = {s["id"] for s in saved_steps}
                    for default in default_steps:
                        if default["id"] not in saved_ids:
                            self.pipe_steps.append(default)
                else:
                    # 兼容旧版本配置
                    self.pipe_steps = default_steps
                    if cfg.get("pipe_rotate"): self.pipe_steps[0]["var"].set(True)
                    if cfg.get("pipe_frame"): self.pipe_steps[1]["var"].set(True)
                    if cfg.get("pipe_pip"): self.pipe_steps[2]["var"].set(True)
                    if cfg.get("pipe_split"): self.pipe_steps[3]["var"].set(True)
                    if cfg.get("pipe_merge"): self.pipe_steps[4]["var"].set(True)
                    if cfg.get("pipe_intro"): self.pipe_steps[5]["var"].set(True)
                    if cfg.get("pipe_fix"): self.pipe_steps[6]["var"].set(True)

            print(f"[配置] 已加载: 套框ROI={self.frame_roi}, 画中画模板={self.pip_template is not None}, 画中画区域={list(self.pip_regions.keys())}", flush=True)
        except Exception as e:
            print(f"[配置] 加载失败: {e}", flush=True)

    # ═══════════════════════════════════════
    #  Video2X 超分处理（快速，多线程）
    # ═══════════════════════════════════════
    def _process_video2x(self, vpath, out, out_name, sr_scale, exe_path, return_path):
        """使用Video2X处理视频，速度快3-5倍"""
        if out_name:
            name = out_name
        else:
            name = os.path.splitext(os.path.basename(vpath))[0] + f"_x{sr_scale}{self._get_output_ext()}"
        outpath = os.path.join(out, name)
        
        info = self._get_video_info(vpath)
        w = info.get("width", 1920)
        h = info.get("height", 1080)
        out_w, out_h = w * sr_scale, h * sr_scale
        self._log(f"  {w}x{h} -> {out_w}x{out_h}")
        self._log(f"  Video2X x{sr_scale} (realesrgan)...")
        self._set_status(f"Video2X x{sr_scale} 处理中...")
        
        # Video2X命令行 (v6 CLI: -s scale, -p processor, -c codec, -e encoder_opts)
        # 注意: realesrgan-plus-anime 只有4x模型，2x需要用 realesr-animevideov3
        if sr_scale <= 2:
            re_model = "realesr-animevideov3"
        else:
            re_model = "realesrgan-plus-anime"
        cmd = [exe_path, '-i', vpath, '-o', outpath,
               '-s', str(sr_scale),
               '-p', 'realesrgan',
               '--realesrgan-model', re_model,
               '-c', 'hevc_nvenc',
               '-e', 'cq=19',
               '-e', 'preset=p5']
        
        self._log(f"  📋 CMD: {' '.join(cmd)}")
        
        try:
            # 实时输出进度
            process = subprocess.Popen(cmd, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                                      text=True, encoding='utf-8', errors='replace', bufsize=1)
            for line in process.stdout:
                line = line.strip()
                if line:
                    self._log(f"  {line}")
                    if '%' in line:
                        self._set_status(f"🚀 Video2X x{sr_scale}: {line}")
            process.wait()
            
            if process.returncode == 0 and os.path.exists(outpath):
                self._log(f"  ✅ Video2X完成: {name}")
                return outpath if return_path else None
            else:
                self._log(f"  ❌ Video2X失败 (code={process.returncode})")
                return None if return_path else None
        except Exception as e:
            self._log(f"  Video2X错误: {e}")
            return None if return_path else None

    # ═══════════════════════════════════════
    #  AnimeJaNai (TensorRT 神经网络超分)
    # ═══════════════════════════════════════
    def _process_ffmpeg_sr(self, vpath, out, out_name=None, sr_scale=2, return_path=False):
        """使用 ffmpeg libplacebo + NVENC 超分"""
        if out_name:
            name = out_name
        else:
            name = os.path.splitext(os.path.basename(vpath))[0] + f"_ffmpeg_sr_x{sr_scale}.mp4"
        outpath = os.path.join(out, name)

        if os.path.exists(outpath) and os.path.getsize(outpath) > 0:
            self._log(f"  ⏭️ 已存在: {name}")
            return outpath if return_path else None

        # 获取源视频信息
        info = self._get_video_info(vpath)
        src_w = info.get("width", 1920)
        src_h = info.get("height", 1080)
        dst_w = src_w * sr_scale
        dst_h = src_h * sr_scale

        # 码率
        try:
            bitrate = int(self.sr_bitrate_var.get()) if hasattr(self, 'sr_bitrate_var') else 8000
        except:
            bitrate = 8000

        self._log(f"  ffmpeg libplacebo x{sr_scale}: {src_w}x{src_h} -> {dst_w}x{dst_h}")

        # 用 bat 文件执行（GBK编码，二进制写入，支持中文路径）
        bat_path = r"C:\tmp\_ffmpeg_sr.bat"
        vf = f"libplacebo=w={dst_w}:h={dst_h}:upscaler=ewa_lanczossharp"
        cmd_line = f'ffmpeg -init_hw_device vulkan=vk:0 -hwaccel auto -i "{vpath}" -vf "{vf}" -c:v h264_nvenc -preset medium -b:v {bitrate}k -c:a copy -y "{outpath}"'
        with open(bat_path, 'wb') as f:
            f.write(('@echo off\r\n' + cmd_line + '\r\n').encode('gbk', errors='replace'))
        self._log(f"  📋 ffmpeg libplacebo + h264_nvenc (VBR {bitrate}k)")
        self._log(f"  📋 CMD: ffmpeg ... {name}")
        try:
            proc = subprocess.Popen(
                ['cmd.exe', '/c', bat_path],
                stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                text=True, encoding='utf-8', errors='replace'
            )
            last_update = time.time()
            for line in proc.stdout:
                line = line.strip()
                if "frame=" in line and time.time() - last_update > 3:
                    self._log(f"    {line[:120]}")
                    last_update = time.time()
            proc.wait(timeout=7200)
            if proc.returncode == 0 and os.path.exists(outpath):
                fsize = os.path.getsize(outpath)
                self._log(f"  ✅ ffmpeg超分完成: {name} ({fsize/1024/1024:.1f}MB)")
                return outpath if return_path else None
            else:
                self._log(f"  ❌ ffmpeg超分失败 (exit={proc.returncode})")
                return None if return_path else None
        except Exception as e:
            self._log(f"  ❌ ffmpeg超分错误: {e}")
            return None if return_path else None

    def _process_animejanai(self, vpath, out, out_name=None, sr_scale=2, return_path=False):
        """使用 aji_encode + AnimeJaNai TensorRT 超分 + 硬件编码"""
        import shutil

        animejanai_dir = r"C:\tmp\sr_tools\animejanai\app"
        aji_encode = os.path.join(animejanai_dir, "animejanai", "inference", "aji_encode.exe")
        if not os.path.exists(aji_encode):
            self._log("  ❌ 未找到 aji_encode.exe，请安装 AnimeJaNai")
            return None if return_path else None

        # 检查CUDA兼容性
        try:
            import re
            result = subprocess.run(['nvidia-smi'], capture_output=True, text=True, encoding='utf-8', errors='replace', timeout=5)
            match = re.search(r'CUDA Version:\s*([\d.]+)', result.stdout)
            if match:
                cuda_ver = float(match.group(1).split('.')[0])
                if cuda_ver >= 14:
                    self._log(f"  ⚠️ AnimeJaNai 不支持 CUDA {match.group(1)}")
                    return None if return_path else None
                else:
                    self._log(f"  ✅ CUDA {match.group(1)} 兼容")
        except Exception as e:
            self._log(f"  ⚠️ 无法检测CUDA版本: {e}")

        if out_name:
            name = out_name
        else:
            name = os.path.splitext(os.path.basename(vpath))[0] + f"_animejanai_x{sr_scale}.mp4"
        outpath = os.path.join(out, name)

        if os.path.exists(outpath) and os.path.getsize(outpath) > 0:
            self._log(f"  ⏭️ 已存在: {name}")
            return outpath if return_path else None

        # 选择slot: 1001=Quality, 1002=Balanced(默认), 1003=Performance
        slot = 1002

        self._log(f"  AnimeJaNai x{sr_scale} (aji_encode + h264_nvenc)...")

        conf_path = os.path.join(animejanai_dir, "animejanai", "animejanai.conf")
        model_dir = os.path.join(animejanai_dir, "animejanai", "onnx")

        cmd = [
            aji_encode,
            "--input", vpath,
            "--output", outpath,
            "--conf", conf_path,
            "--slot", str(slot),
            "--model-dir", model_dir,
            "--vcodec", "h264_nvenc",
            "--progress", "line",
            "--decoder", "cpu",
        ]

        self._log(f"  📋 CMD: aji_encode ... {name}")

        try:
            proc = subprocess.Popen(
                cmd, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                text=True, encoding='utf-8', errors='replace',
                cwd=animejanai_dir
            )
            last_update = time.time()
            last_line = ""
            while True:
                line = proc.stdout.readline()
                if not line and proc.poll() is not None:
                    break
                line = line.strip()
                if line:
                    last_line = line
                    if time.time() - last_update > 3:
                        self._log(f"    {line[:120]}")
                        last_update = time.time()

            proc.wait(timeout=7200)
            if proc.returncode == 0 and os.path.exists(outpath):
                fsize = os.path.getsize(outpath)
                self._log(f"  ✅ AnimeJaNai 完成: {name} ({fsize/1024/1024:.1f}MB)")
                return outpath if return_path else None
            else:
                self._log(f"  ❌ AnimeJaNai 失败 (exit={proc.returncode})")
                if last_line:
                    self._log(f"    {last_line}")
                return None if return_path else None
        except Exception as e:
            self._log(f"  ❌ AnimeJaNai错误: {e}")
            return None if return_path else None

    # ═══════════════════════════════════════
    #  Video2X 快速模式（libplacebo + anime4k着色器）
    # ═══════════════════════════════════════
    def _process_video2x_fast(self, vpath, out, out_name, sr_scale, exe_path, return_path):
        """使用Video2X的libplacebo模式，速度快10倍+"""
        if out_name:
            name = out_name
        else:
            name = os.path.splitext(os.path.basename(vpath))[0] + f"_fast_x{sr_scale}.mp4"
        outpath = os.path.join(out, name)

        # 获取原始分辨率，计算目标
        info = self._get_video_info(vpath)
        w = info.get("width", 1920)
        h = info.get("height", 1080)
        target_w = w * sr_scale
        target_h = h * sr_scale

        self._log(f"  Video2X快速 x{sr_scale} (libplacebo)...")
        self._set_status(f"Video2X快 x{sr_scale} 处理中...")

        # libplacebo用 -w -h 指定目标分辨率
        cmd = [exe_path, '-i', vpath, '-o', outpath,
               '-w', str(target_w), '-h', str(target_h),
               '-p', 'libplacebo',
               '--libplacebo-shader', 'anime4k-v4-a+a',
               '-c', 'hevc_nvenc',
               '-e', f'b={self.sr_bitrate_var.get()}k',
               '-e', 'preset=p5']

        self._log(f"  CMD: video2x ... {name}")

        try:
            process = subprocess.Popen(cmd, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                                      text=True, encoding='utf-8', errors='replace', bufsize=1)
            for line in process.stdout:
                line = line.strip()
                if line:
                    self._log(f"  {line}")
                    if '%' in line or 'frame=' in line:
                        self._set_status(f"Video2X快 x{sr_scale}: {line}")
            process.wait()

            if process.returncode == 0 and os.path.exists(outpath):
                self._log(f"  Video2X快完成: {name}")
                return outpath if return_path else None
            else:
                self._log(f"  Video2X快失败 (code={process.returncode})")
                return None if return_path else None
        except Exception as e:
            self._log(f"  Video2X快错误: {e}")
            return None if return_path else None

    # ═══════════════════════════════════════
    #  mpv超分处理（libplacebo，最快39FPS）
    # ═══════════════════════════════════════
    def _process_mpv_sr(self, vpath, out, out_name, sr_scale, mpv_path, return_path):
        """使用mpv+libplacebo处理视频，速度最快（39FPS 2x / 7FPS 4x）"""
        if out_name:
            name = out_name
        else:
            name = os.path.splitext(os.path.basename(vpath))[0] + f"_mpv_sr_x{sr_scale}.mp4"
        outpath = os.path.join(out, name)
        
        info = self._get_video_info(vpath)
        w = info.get("width", 1920)
        h = info.get("height", 1080)
        out_w = w * sr_scale
        out_h = h * sr_scale
        
        self._log(f"  ⚡ mpv超分 x{sr_scale} 处理中（libplacebo）...")
        self._set_status(f"mpv超分 x{sr_scale}: {w}x{h}->{out_w}x{out_h}")
        self._log(f"  {w}x{h} -> {out_w}x{out_h}")

        # 4x用hevc_nvenc（支持8K），2x用h264_nvenc
        if sr_scale >= 4 or out_w > 4096 or out_h > 4096:
            vcodec = 'hevc_nvenc'
            self._log(f"  使用HEVC编码（支持8K）")
        else:
            vcodec = 'h264_nvenc'
        
        # mpv lavc模式：libplacebo滤镜 + 软件编码（兼容性最好）
        # 注意：NVENC需要驱动570.0+，AnimeJaNai需要CUDA 11-12，存在矛盾
        # 使用libx265软件编码确保兼容性
        cmd = [mpv_path, vpath,
               '--vo=lavc',
               '--hwdec=auto',
               f'--vf=lavfi=[libplacebo=w={out_w}:h={out_h}:upscaler=ewa_lanczossharp]',
               '--ovc=libx265',
               '--ovcopts-add=crf=19',
               '--ovcopts-add=preset=medium',
               '--oac=aac',
               '--oacopts-add=b=192k',
               f'--o={outpath}',
               '--no-audio-display',
               '--no-sub']
        
        self._log(f"  📋 mpv ... {name} ({vcodec})")
        
        try:
            process = subprocess.Popen(cmd, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                                      text=True, encoding='utf-8', errors='replace', bufsize=1)
            fps_val = 0
            for line in process.stdout:
                line = line.strip()
                if not line:
                    continue
                # 解析fps进度（格式: AV: 00:00:15 / 00:00:30 (38.9fps)）
                if 'fps' in line and 'AV:' in line:
                    import re
                    m = re.search(r'(\d+\.?\d*)fps', line)
                    if m:
                        fps_val = float(m.group(1))
                    # 提取时间进度
                    tm = re.search(r'AV: (\d+:\d+:\d+) / (\d+:\d+:\d+)', line)
                    if tm:
                        self._set_status(f"mpv超分 x{sr_scale}: {tm.group(1)}/{tm.group(2)} ({fps_val:.0f}fps)")
                elif 'error' in line.lower() or 'failed' in line.lower():
                    self._log(f"  ⚠ {line}")
            process.wait()
            
            if process.returncode == 0 and os.path.exists(outpath):
                size_mb = os.path.getsize(outpath) / 1024 / 1024
                self._log(f"  ✅ mpv超分完成: {name} ({size_mb:.1f}MB, {fps_val:.0f}fps)")
                return outpath if return_path else None
            else:
                self._log(f"  ❌ mpv超分失败 (code={process.returncode})")
                return None if return_path else None
        except Exception as e:
            self._log(f"  ❌ mpv超分错误: {e}")
            return None if return_path else None


if __name__ == "__main__":
    try:
        if HAS_DND:
            root = tkinterdnd2.Tk()
        else:
            root = tk.Tk()
        VideoProcessor(root)
        root.mainloop()
    except Exception as e:
        import traceback
        traceback.print_exc()
        input(f"\n❌ 错误: {e}\n按回车退出...")
