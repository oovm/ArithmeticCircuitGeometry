import ACG

open ACG Set

namespace ACGTest

/-- M0 验收：两轴模型的非空谱（`spectrum.two-axis`）。 -/
example : Spectrum TwoAxis ⟨2, 1⟩ = Icc 1 2 := TwoAxis.spectrum_twoAxis_fst

example : Spectrum TwoAxis ⟨1, 2⟩ = Icc 1 2 := TwoAxis.spectrum_twoAxis_snd

/-- M0 验收：空谱具体模型（单点资源，`U ∥ U = U`）。 -/
example : Spectrum Collapsed ⟨⟩ = ∅ := Collapsed.spectrum_empty

-- 审计入口：以下 `#print axioms` 在 CI 中核对，只允许标准公理。
#print axioms ACG.tendsto_log2_batch

#print axioms ACG.ruler_eq_of_squeeze

#print axioms ACG.TwoAxis.ruler_classification

#print axioms ACG.Collapsed.spectrum_empty
