# VideoCraft - 视频处理工具

一款基于 Python + customtkinter 的视频批量处理工具，支持 NVENC 硬件加速。

## 功能

- **画中画** - 多视频合成画中画效果
- **视频套框** - 自定义 ROI 区域套框
- **横转竖** - 90°/180° 旋转 + 背景填充
- **流水线串联** - 多步骤自动串联处理
- **超分辨率** - AnimeJaNai / Video2X / Real-ESRGAN
- **RIFE 插帧** - 视频帧率提升
- **片头片尾** - 自动拼接片头片尾
- **音频处理** - FLAC 24-bit 无损音频
- **批量处理** - 支持文件夹批量处理

## 环境要求

- Windows 10/11
- Python 3.10+
- FFmpeg (需在 PATH 中)
- NVIDIA GPU (可选，用于 NVENC 加速)

## 安装

```bash
pip install customtkinter tkinterdnd2 numpy
```

## 使用

```bash
python video_processor.py
```

或双击 `启动.bat`

## 配置

首次运行会自动生成 `video_processor_config.json`，可在界面中调整：
- 输出目录
- 编码器 (hevc_nvenc / h264_nvenc / libx265 / libx264)
- 码率
- 帧率

## 截图

![VideoCraft](screenshot.png)

## 许可证

MIT License
