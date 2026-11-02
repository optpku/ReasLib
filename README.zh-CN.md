# ReasLib

[English](README.md) | 简体中文

ReasLib 是一个 Lean 数学库，从已有形式化成果中构建可复用的数学定义与结果，并整合了 [Stacks Project 的 Lean 形式化](https://github.com/optpku/stacks)。内容涵盖分析、优化、代数、拓扑和代数几何等领域。

可复用的库模块位于 `ReasLib/`；`Books/` 保存整合后的教材形式化源码，`stacks_project/` 保存与来源对应的 Stacks 文件。

## 当前状态

- Lean：**4.32.0**，版本固定于 [lean-toolchain](lean-toolchain)。
- mathlib：提交 `81a5d257c8e410db227a6665ed08f64fea08e997`，固定于 [lakefile.lean](lakefile.lean)。
- Stacks 整合内容包含**尚未完成的证明**。含有 `sorry` 的模块即使编译通过，也不代表相关陈述已经得到证明；使用具体结果前请查看源码。

## 使用定理库

可按需导入单个模块，以缩小依赖范围，例如：

```lean
import ReasLib.Optimization
```

现有 Stacks 整合入口导入已注册的公共主题模块：

```lean
import ReasLibStacks
```

可从 [ReasLib/](ReasLib/) 浏览数学模块，包括[优化](ReasLib/Optimization/)和[分析](ReasLib/Analysis/)。[优化模块指南](docs/algorithms.md)和[次微分指南](docs/subdifferential.md)介绍部分接口。[ReasLib.lean](ReasLib.lean) 提供现有 ReasLib 入口。

## 来源

- [ReasBook](https://github.com/optpku/ReasBook)：整合后的教材形式化源码位于 [Books/](Books/)，原始来源版本记录于 [NOTICE](NOTICE)。
- [optpku/stacks](https://github.com/optpku/stacks)：提供整合的源码、公共模块及来源对应文件。参见 [Stacks 来源说明](docs/stacks/README.md)和[署名信息](ATTRIBUTION.md)。
- [Optlib 整合说明](OPTLIB_MERGE.md)：优化库整合及来源记录。

形式化源码在整合过程中可能经过修改；原作者信息和适用的许可声明继续保留。

## 许可证

项目代码采用 [Apache License 2.0](LICENSE)。引入内容保留其适用的署名与许可条款，详见 [NOTICE](NOTICE)、[ATTRIBUTION.md](ATTRIBUTION.md) 和 [LICENSES/](LICENSES/)。Stacks Project 原始文本的许可条款另见署名文件。
