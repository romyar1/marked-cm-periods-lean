import ColmezArithmetic.RankKernelIntegral

/-!
# Folding one principal-level column

We first unfold a periodized integrable function against an arbitrary
automorphic test form. For a product with a single finite coset indicator,
the finite integral contributes precisely the volume of the level.

The proof of the finite integration adapts Axiom Math,
`New/Spanning/Unfolding/PoincareSeries.lean`, lines 687–718 and
`Lib/Adelic/TraceFormula/OrbitalUnfolding.lean`, lines 244–275,
revision c578e9b1 under Apache 2.0. See `third_party/erh-totally-real`.
-/

noncomputable section
open New New.Space NumberField MeasureTheory Measure Complex
open scoped Classical InnerProductSpace ComplexConjugate

namespace Colmez.RankChain
variable {E ι : Type} [Field E] [CMType E] [Fintype ι] [DecidableEq ι]
    {ε : ι → ℤˣ} {V : Space E ι ε} {a : GInf E ε → ℂ}
    {J : Subgroup (Gf E ι)} [hJ : IsLevel J] {d : ℂ}
    {y z : levelSpace (V.formRep a) J}

omit hJ in
set_option maxHeartbeats 400000 in
theorem unfold_column {f : G E ε → ℂ} (hf : Integrable f)
    (hz : ∀ h : G E ε, z.val h = d * ∑' γ : V.Γ, f (γ.val * h)) :
    ⟪y,z⟫_ℂ = d * ∫ h : G E ε, f h * star (y.val h) := by
  have hi := y.val.prop.conj.isBoundedMeasurable.integrable_mul_comp hf id
  have hγ (γ : V.Γ) (h : G E ε) : y.val (γ.val * h) = y.val h :=
    y.val.prop.rat_mul γ.val γ.prop h
  change ⟪y.val,z.val⟫_ℂ = _
  rw [inner_eq_petersson, petersson]
  refine Eq.trans ?_ (congrArg (d * ·) (integral_quotMeasure_tsum_eq V.Γ hi))
  rw [← integral_const_mul]
  refine integral_congr_ae (.of_forall fun h ↦ ?_)
  simp only [hz, hγ, tsum_mul_right]
  exact mul_comm _ _ |>.trans (mul_assoc _ _ _)

variable (J) in
def classSeed (u : Gf E ι) (B : GInf E ε → ℂ) (h : G E ε) : ℂ :=
  B h.1 * (J : Set (Gf E ι)).indicator 1 (u⁻¹ * h.2)

set_option maxHeartbeats 400000 in
theorem fold_column {B : GInf E ε → ℂ} (hB : Integrable B) (u : Gf E ι)
    (hz : ∀ h : G E ε, z.val h = d * ∑' γ : V.Γ, classSeed J u B (γ.val * h)) :
    ⟪y,z⟫_ℂ = d * ((volume.real (J : Set (Gf E ι)) : ℂ) *
      ∫ x : GInf E ε, B x * star (y.val (x,u))) := by
  let χ : Gf E ι → ℂ := fun v ↦ (J : Set (Gf E ι)).indicator 1 (u⁻¹ * v)
  have hχ : ∫ v : Gf E ι, χ v = volume.real (J : Set (Gf E ι)) := by
    rw [integral_mul_left_eq_self (Set.indicator _ 1), Pi.one_def,
      integral_indicator_const _ hJ.isOpen.measurableSet, real_smul, mul_one]
  have hi : Integrable χ := .of_integral_ne_zero (hχ.trans_ne
    (Complex.ofReal_ne_zero.mpr (measureReal_pos_of_isLevel J).ne'))
  rw [unfold_column (hB.mul_prod hi) hz, mul_comm (volume.real _ : ℂ), ← hχ, ← integral_prod_mul _ χ]
  congr 1
  refine integral_congr_ae (.of_forall fun h ↦ ?_)
  by_cases hh : u⁻¹ * h.2 ∈ J
  · have hv : y.val h = y.val (h.1,u) := by
      simpa using mem_levelSpace_formRep_iff.mp y.prop _ hh (h.1,u)
    simp only [hv]
    ring
  · simp [χ, Set.indicator_of_notMem hh]

end Colmez.RankChain
