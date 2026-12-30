# TCS500 #178 · Lean v2

本目录对应 48 页、九节的 v2 论文。可单独复制整个目录构建。公开版 v2 对应开发稿 v6。为保留可核验的源码摘要，模块仍沿用 `V6` 前缀，注释中的 v5、v6 也沿用开发稿编号。所有本地导入都在本目录内。

[九节稿](../paper/paper.tex) · [PDF](../paper/paper.pdf) · [验证日志](verification.log) · [验算脚本](verify.py) · [外部定义和许可](NOTICE.md)

## 从通用树到判定机器

- [通用树定理 3.9](Direct/V6Test.lean) 的 `Direct.Graded.Frame.universal` 比较两个有限着色多预序结构。它不假设乘法。`oneTree` 给出单棵普通测试树，`fixedRoot` 处理固定根。
- [第 5.7 节](Direct/V6TopChain.lean) 的 `topChain` 只看最高等级。它把颜色表重复 $|U_k|$ 轮，在其中一整轮里找出同一等价类的见证。`chainSufficiency` 先得 $p_h$ 的转移，再投影得到 $K$ 的转移。
- [共同根定理 5.12 和推论 5.13](Direct/V6Quotient.lean) 的 `jointRoot`、`commonAbove` 和 `allTemplates` 把同一个目标点放在对等级、参数和图式的全称量词之前。`allTemplates` 对每个源点同时处理它的全部联合标签。它保证擦除注记后的语义实现，目标点无需复现原联合推导。
- 两条路线各自推出下表的两个机器定理。[推论 9.3](Direct/V6Precision.lean) 的 `DirectTests.Finite.simultaneousTables` 给出可计算的共同精度、一张代表词表，以及由这张表计算各级状态行的算法。

| 充分性证明 | 固定深度，命题为 `AtlasA.TCS6561` | 输入包含深度，命题为 `AtlasA.Recursive DirectTests.Finite.fullLanguage` |
| --- | --- | --- |
| [§5.7 最高等级重复链](Direct/V6ChainMachine.lean) | `TCS500.Atlas.TCS6561ByChain` | `DirectTests.Finite.uniformByChain` |
| [§5.8 多等级共同根](Direct/DirectConclusion.lean) | `TCS500.Atlas.TCS6561` | `DirectTests.Finite.uniform_machine` |

两条证明共用有限实现、证书搜索和机器编译。第 5.7 节无需逐级选根的嵌套假设。第 5.8 节还给出了同一目标点实现各等级全部普通读出的加强结论。

## 按新版章节定位

表内使用声明的末段名称。点击文件可以查看精确参数、假设和量词。

| 论文位置 | Lean 声明和代码 |
| --- | --- |
| §1，定理 1.1、1.3 | [证书充分性 sound](Direct/DirectTransfer.lean)、[ordered_transfer、ordered_member 和机器](Direct/DirectConclusion.lean) |
| §1.5，稳定性的短证 | [stabilize](Supplement/StableAF.lean)、[layer_sound](Supplement/TreeLayer.lean)、[joinRoot](Supplement/TreeJoin.lean)、[matchAF、abstractTransfer、byStability](Supplement/TreeStability.lean) |
| §2，引理 2.3–2.4、推论 2.5 | [cut、insertRel](Direct/DirectComparison.lean)、[eventualPowers](Direct/DirectCofinal.lean)、[具体商上的 nested](Direct/DirectConcrete.lean) |
| §3，定义及引理 3.4–3.5 | [Frame、Good、Real、Supports](Direct/V6Base.lean)、[Template、Reads、Models](Direct/V6Template.lean)、[constant_round、recover、test_height](Direct/V6Expand.lean) |
| §3，推论 3.6、引理 3.7–3.8 | [forest_iff、pinnedTest](Direct/V6Forest.lean)、[单级展开](Direct/DirectUnfold.lean)、[outerBound、pathBound](Direct/V6Size.lean) |
| §3，定理 3.9、推论 3.10–3.11 | [univ、compress、read_univ、refineFrom](Direct/V6Universal.lean)、[universal、fixedRoot、singleRoot](Direct/V6Test.lean)、[三点反例](Direct/V6Counterexample.lean)、[table_covers](Direct/V6Table.lean) |
| §4，乘积、联合关系与供给 | [乘积和结构映射](Direct/DirectDiagram.lean)、[联合关系](TCS178.lean)、[供给不动点](Direct/DirectFixed.lean)、[观察界反例](Direct/V6Gap.lean) |
| §4.2 和 §4.5，一元奇偶反例 | [三色商与自动机](Supplement/ParityDFA.lean)、[adjacent](Supplement/ParityPowers.lean)、[obstruction、noRepair](Supplement/ParityStage.lean)、[strictAt、ordinary、parityGap](Supplement/ParityExample.lean) |
| §4，引理 4.9–4.14 | [forgetReal、jointRead](Direct/V6Forget.lean)、[eraseTrue](Direct/V6Erase.lean)、[erase_reads_iff](Direct/V6Tags.lean)、[truthLift](Direct/DirectTruncate.lean)、[单树测试](Direct/DirectTower.lean)、[commonAnnotation](Direct/V6Annotation.lean) |
| §5，定理 5.3–5.4 | [chainSufficiency](Direct/V6TopChain.lean)、[sound](Direct/DirectTransfer.lean)、[certificate](Direct/DirectMain.lean) |
| §5，引理 5.5–5.6 | [Read.product、Read.lift](Direct/DirectRead.lean)、[supplyTree_step](Direct/V6SupplyTree.lean)、[supplyTree_project、treeWitness](Direct/V6Reading.lean) |
| §5，引理 5.7–5.10 | [commonWitness](Direct/V6Witness.lean)、[guardInsertion、assemble](Direct/DirectRoot.lean)、[treeMiddle、treeInputs](Direct/V6Guard.lean)、[代价下降](Direct/DirectDecrease.lean)、[插入项](Direct/DirectInsert.lean) |
| §5，定理 5.11 | [有限实现归纳](Direct/DirectRealize.lean)、[treeRealization](Direct/V6Guard.lean) |
| §5.7，定理 5.3 的链证明 | [colorList、repeatedChain](Direct/V6ChainFrame.lean)、[chainSlots](Direct/V6ChainSlots.lean)、[topChain、chainSufficiency](Direct/V6TopChain.lean) |
| §5.8，定理 5.12、推论 5.13 | [singleTest](Direct/V6Single.lean)、[jointRoot、allReadings、allTemplates](Direct/V6Quotient.lean) |
| §6，定理 6.1、引理 6.2、命题 6.3 | [SplitSystem.uniform、exactHeight](Direct/V6Splitting.lean)、[binaryHeight、binary](Direct/DirectVisits.lean)、[联合切分](Direct/DirectSplitting.lean)、[splitOnQuotients](Direct/DirectProducts.lean) |
| §7，命题 7.1、引理 7.2–7.3 | [单级扩张](Direct/DirectAdjoin.lean)、[观测秩](Direct/DirectObserve.lean)、[stationary](Direct/DirectStabilize.lean) |
| §7，引理 7.4–7.5 | [TCS178.Blocks.partition](TCS178.lean)、[抽象 uniformCoverage](Direct/V6Product.lean)、[具体 combineProducts](Direct/V6ProductInstance.lean)、[combine、extend](Direct/DirectThreshold.lean) |
| §8，引理 8.1–8.4、命题 8.5 | [多级扩张](Direct/DirectTower.lean)、[几乎全性](Direct/DirectAF.lean)、[记录匹配](Direct/DirectMatch.lean)、[recover、records](Direct/DirectRecover.lean) |
| §8，引理 8.6–8.7 | [badIntervals](Direct/DirectSelection.lean)、[eventual_reference、descending、certificate](Direct/DirectCertificate.lean)、[商上的 eventual_reference](Direct/V6Eventual.lean) |
| §9，推论 9.1–9.4 | [allLevels](Direct/V6Quotient.lean)、[allRowTests](Direct/V6Rows.lean)、[readsGrade、gradeMoves](Direct/V6Grade.lean)、[computeLast、commonRows、simultaneousTables](Direct/V6Precision.lean)、[链证明的机器](Direct/V6ChainMachine.lean)、[共同根证明的机器](Direct/DirectConclusion.lean) |

## 第 1.5 节为什么还需要证书

[抽象转移](Supplement/TreeStability.lean)只假设有限颜色表、各精度的有限多预序结构和树实现沿精度向下保持。将同等级的边保留在树中，把更高等级的孩子作为节点标签的一部分。由高到低应用弱树定理和有限族匹配，得到几乎全性。若实现集合无限次严格缩小，每次选一棵失去的树就构成坏序列。因此存在稳定精度。对目标商中每个点各取一棵失败的树，合并它们的根，即得反证。

`byStability` 将该结论用于正文的商，不依赖联合实现或证书。这个证明没有给出停止搜索的条件。第 5–8 节同时证明有限证书存在和每张成功证书都足够，才得到第 9 节的算法。

## 证明中容易混淆的地方

1. **支撑和固定根。** `Supports x t` 允许实现在锚点上方，`Real x t` 要求根取值为 `x`。零级只标识固定根。普通树复用 `Concrete` 的树形，普通语义忽略数值域。共用同一槽位时，所有高等级分支必须由该次使用选定的同一点支持。
2. **选根的假设。** 一般包含判据不要求各等级嵌套。逐级选根才需要目标的高等级比较蕴含低等级双向比较。具体实例的 `nested` 从有限测试推出这一性质。`Counterexample.incompatible` 验证了缺少该条件时的三点反例。
3. **统一注记。** `commonAnnotation` 给整棵普通通用树统一设置界，擦除后连槽位次序也保持。`singleTest` 用它将一级测试树作为唯一孩子挂到零级根。通过 `treeRealization` 获得一个根后，再用 `singleRoot` 逐级选取同一源点的槽位。`Gap.strict` 给出抽象的两元素例子。`ParityDFA.parityGap` 进一步在实际一元词商上证明了第 4.5 节的反例。Lean 的精度零商还记录初始测试，因此需要先投影到空词、正偶长和奇长这三个颜色。对所有正精度，`strictAt` 使用 $m=|U_k|!$ 和 $a^m,a^{m+1}$ 证明同一点在界 0 不能供给，在界 1 可以供给。`ordinary` 验证了界 0 的请求擦除标签后仍可实现。
4. **切分与覆盖。** `SplitSystem.uniform` 使用 $\rho+2H_\rho-1$。`binaryHeight` 实例化此界，算法沿用正文中 $d(k)=\rho+2|U_\rho|+1$。分块界为 $b(2s+1)+s$，其中 $s=2^b$。Lean 用最后一段与首段不交的同像短区间证明这个界。`combineProducts` 取实际商与旧标签的乘积，证明抽象迭代阈值不超过程序使用的可计算上界。
5. **精度的量词。** `eventual_reference` 先选统一阈值，此后每个起始精度都能处理所有更高精度。搜索仍检查 $K=N_1$ 上的证书。推论 9.3 的算法另取所选向量的末坐标 $p_h$。`commonRows` 使用原高度 $h$ 的同一代表词表，只改变行测试中的等级。$p_h$ 是这份证书中最小的参考精度，没有声称它是所有可能算法的最优精度。
6. **范围。** 第 3 节的布尔表算法有正确性、轮数及表项数证明，按点对存储，未形式化位复杂度和共享 DAG 的运行时间。第 9 节引述的半层级外部归约未在本项目中证明。两条路线的机器定理都处理整数层级。第 1.5 节和第 4.5 节的补充证明单独验证。历史说明与文献归属不属于机器定理。

## 如何复核

在 `lean/` 运行 `python3 -B check.py --paper` 可将当前 Lean 源码、审计记录、论文源码和 PDF 与本次验证的摘要核对。单独复制 Lean 目录后，运行 `python3 -B check.py` 可只核对 Lean 文件。本地摘要用来发现版本错配，不能代替重新构建。

本次构建使用本地预编译依赖，没有 Git 元数据。已逐一比较 Mathlib 归档 `0df444a360eaa60ab8c11dca51a86af692955474` 与缓存中 `Mathlib/` 下的 8311 个 Lean 源文件，内容相同。

需要 Lean 4.33.1 和 `lakefile.toml` 固定的 Mathlib 版本。首次准备依赖后，在本目录运行以下命令。

~~~sh
lake update
lake exe cache get
python3 -B verify.py --jobs 3 > verification-new.log
~~~

已有同版本 Lake 依赖时，可给脚本传入 `--packages /path/to/.lake/packages`，需要指定工具链时使用 `--lean /path/to/bin/lean`。脚本从空目录按导入顺序编译，隔离本地模块搜索路径，计算源码摘要，再用 `leanchecker --fresh -v DirectAudit` 把整个导入闭包的常量回放到空环境中。

[构建日志](verification.log)分两部分。主证明从空目录编译 177 个模块，随后执行独立内核回放和 `Route.lean` 检查。补充部分在同一构建目录中另编译 9 个模块，用 `leanchecker --fresh -v SupplementAudit` 回放它们及依赖。两个部分分别记录。

[DirectAudit](Direct/DirectAudit.lean) 检查 453 项具名结果的公理依赖。[Route](Direct/Route.lean) 从表中四个机器定理遍历实际证明项，检查两条路线都经过新版的有限实现、切分、覆盖和参考精度引理，且不调用旧版充分性证明。它还要求第 5.7 节经过最高等级重复链，排除对第 5.8 节共同根和统一注记的依赖。部分旧辅助声明保留作对照。

[SupplementAudit](Supplement/SupplementAudit.lean) 另检查 35 项具名结果。稳定性证明必须调用树匹配与合根，不能依赖证书或共同根定理。奇偶例子必须经过真实商投影、相邻幂比较、零坐标限制和完整扩张。只有两个部分的 `VERIFIED` 行都出现才算全部通过。

本地验证不涉及 Prove2Me 提交。上游定义原样保留。`Def_TCS500_A_Foundations.lean` 的旧导入会打印一次弃用提示，出处和文件摘要见 [NOTICE.md](NOTICE.md)。
