import ColmezArithmetic.RankBesselOrbits

/-!
# The archimedean cutoffs exist for every cell

A rational element is determined by one archimedean component.
The finite components of the stabilizer lie in a fixed compact set,
so its image at infinity is discrete. A cutoff for its counting
measure then gives the required local partition of unity.

The coordinate computation adapts Axiom Math,
`Lib/Adelic/TraceFormula/OrbitalUnfolding.lean`, lines 188–197,
and the cutoff argument `New/Spanning/Unfolding/Setup.lean`,
lines 1262–1286, revision c578e9b1 under Apache 2.0. See
`third_party/erh-totally-real`.
-/

noncomputable section
open New New.Space New.Grading MeasureTheory Measure NumberField
open scoped Classical

namespace Colmez.RankChain
variable {E ι X C : Type} [Field E] [CMType E] [Fintype ι] [DecidableEq ι]
    [DecidableEq X] {s : ℕ} {ε : ι → ℤˣ} {N : E} {V : Space E ι ε}
    (Y : Grading V N X s) (J : Subgroup (Gf E ι)) (a : Y.besselFin)

def stabReal : besselStab Y J a →* GInf E ε where
  toFun γ := γ.val.val.val.1
  map_mul' _ _ := rfl
  map_one' := rfl

private theorem rational_fst (V : Space E ι ε) (γ : U V.J) (w : InfinitePlace E) :
    ((V.ratEmbed γ).1 w : Matrix ι ι ℂ) =
      ((V.x.map (evalInf w))⁻¹ : GL ι ℂ) * (γ : Matrix ι ι E).map (Φ w) *
        (V.x.map (evalInf w) : GL ι ℂ) := by
  have he : evalInf w ∘ toAdele = (Φ w : E → ℂ) := rfl
  change (V.ratEmbed γ).adeleMatrix.map (evalInf w) = _
  rw [adeleMatrix_ratEmbed, Matrix.map_mul, Matrix.map_mul, Matrix.map_map, he, ← map_inv]
  rfl

private theorem injective_at_infty {γ δ : G E ε} (hγ : γ ∈ V.Γ) (hδ : δ ∈ V.Γ)
    (h : γ.1 = δ.1) : γ = δ := by
  obtain ⟨γ,rfl⟩ := hγ
  obtain ⟨δ,rfl⟩ := hδ
  let w : InfinitePlace E := Classical.arbitrary _
  have he : ((V.ratEmbed γ).1 w : Matrix ι ι ℂ) = ((V.ratEmbed δ).1 w : Matrix ι ι ℂ) :=
    congrArg (fun z : USign ε ↦ (z : Matrix ι ι ℂ)) (congrFun h w)
  rw [rational_fst, rational_fst] at he
  have he' : (V.x.map (evalInf w))⁻¹ * (γ.val.map (Φ w)) * V.x.map (evalInf w) =
      (V.x.map (evalInf w))⁻¹ * (δ.val.map (Φ w)) * V.x.map (evalInf w) :=
    Units.ext he
  apply congrArg V.ratEmbed
  apply Subtype.ext
  have hh := mul_left_cancel (mul_right_cancel he')
  simpa only [Matrix.GeneralLinearGroup.ext_iff, Matrix.GeneralLinearGroup.map_apply,
    Matrix.map_apply, (Φ w).injective.eq_iff] using hh

theorem stabReal_injective : Function.Injective (stabReal Y J a) := by
  intro γ δ h
  exact Subtype.ext (Subtype.ext (Subtype.ext (injective_at_infty
    (Subgroup.mem_subgroupOf.mp γ.val.prop).1 (Subgroup.mem_subgroupOf.mp δ.val.prop).1 h)))

variable [IsLevel J]

theorem stabReal_discrete : DiscreteTopology (stabReal Y J a).range := by
  refine continuous_subtype_val.discrete_of_tendsto_cofinite_cocompact
    (tendsto_cofinite_cocompact_iff.2 fun K hK ↦ ?_)
  let L : Set (Gf E ι) := (fun k ↦ a.val * k * a.val⁻¹) '' (J : Set (Gf E ι))
  have hL : IsCompact L := IsLevel.isCompact.image (by fun_prop)
  have hfin : Set.Finite ((V.Γ : Set (G E ε)) ∩ (K ×ˢ L)) :=
    ((hK.prod hL).inter_left V.Γ.isClosed_of_discreteTopology).finite
      (IsDiscrete.mono ⟨mod_cast inferInstance⟩ inf_le_left)
  refine (hfin.image Prod.fst).of_injOn (f := Subtype.val) ?_ Subtype.val_injective.injOn
  rintro ⟨_,γ,rfl⟩ hγ
  refine ⟨γ.val.val.val, ⟨(Subgroup.mem_subgroupOf.mp γ.val.prop).1, hγ, ?_⟩, rfl⟩
  exact ⟨_,γ.prop, by simp [mul_assoc]⟩

theorem exists_bessel_cutoff :
    ∃ β : GInf E ε → ENNReal, Measurable β ∧
      ∀ x, ∑' γ : besselStab Y J a, β (γ.val.val.val.1 * x) = 1 := by
  let := stabReal_discrete Y J a
  obtain ⟨β,hβ,hpart⟩ := (hasCutoff_count (Γ := (stabReal Y J a).range)).1
  refine ⟨β,hβ,fun x ↦ ?_⟩
  calc
    _ = ∑' r : (stabReal Y J a).range, β (r • x) :=
      (MonoidHom.ofInjective (stabReal_injective Y J a)).toEquiv.tsum_eq fun r ↦ β (r • x)
    _ = ∫⁻ r : (stabReal Y J a).range, β (r • x) ∂count := (lintegral_count _).symm
    _ = 1 := hpart x

end Colmez.RankChain
