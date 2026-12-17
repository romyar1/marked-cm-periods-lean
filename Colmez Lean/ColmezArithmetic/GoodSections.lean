import ColmezArithmetic.GoodArguments
import ColmezArithmetic.GoodTranslate

/-!
# Theta expansions before the simultaneous direction changes
-/

noncomputable section
namespace Colmez.Local.Good

open New MvPowerSeries Fixed Finset

variable {I σ m n : Type} [Fintype I] [DecidableEq I] [Fintype m] [DecidableEq m]
    [Fintype n] {p : ℕ} [Fact p.Prime] {U F : MvPowerSeries I ℂ_[p]}

omit [DecidableEq I] in
theorem theta_subst {X : I → MvPowerSeries σ ℂ_[p]} (hx : Admissible X) (h : ThetaCell U F) :
    ThetaCell (U.subst X) (F.subst X) := by
  obtain ⟨G,hG,rfl⟩ := h.factor
  have hi := integral_subst hx hG
  let f : MvPowerSeries σ (valRingCp p) := fun d => ⟨coeff d (G.subst X),mem_valRingCp.mpr (hi d)⟩
  have he : seriesToCp f = G.subst X := by
    ext d
    rw [seriesToCp,coeff_map]
    rfl
  refine ⟨1,f,by simp,?_,?_⟩
  · rw [he,subst_mul hx.has]
    simp [show (fun _ : σ => (1 : ℂ_[p])) = 1 from rfl,mul_comm]
  · simpa [show (fun _ : σ => (1 : ℂ_[p])) = 1 from rfl] using Equivalent.refl (U.subst X)

def injectCell (c : m × n) (F : MvPowerSeries I ℂ_[p]) : MvPowerSeries (I × m × n) ℂ_[p] :=
  F.subst (fun i => X (i,c))

/-- A single expansion on the original matrix of scaled Lie variables.
Its coefficients and cell translates work for every list of directions. -/
def SectionExpansion (U : MvPowerSeries I ℂ_[p]) (t : I → ℂ_[p])
    (G : MvPowerSeries (I × m × n) ℂ_[p]) : Prop :=
  ∃ (k : ℕ) (V : Fin k → m × n → MvPowerSeries I ℂ_[p]) (w : Fin k → valRingCp p),
    rescale (fun z => t z.1) G = ∑ j, C (w j : ℂ_[p]) * ∏ c, injectCell c (V j c) ∧
    ∀ j c, ThetaCell U (V j c)

variable (u : Lists I n m (valRingCp p))

omit [DecidableEq I] [DecidableEq m] [Fintype n] [Fintype I] in
theorem admissible_coordinates (c : m × n) :
    Admissible (fun i => coordinates u i c) := by
  refine ⟨fun i => coordinates_zero u i c,fun i d => ?_⟩
  exact mem_valRingCp.mp (coordinates_integral u i c d.degree d le_rfl)

omit [DecidableEq I] [DecidableEq m] in
theorem injectCell_subst (c : m × n) (F : MvPowerSeries I ℂ_[p]) :
    (injectCell c F).subst (fun z => coordinates u z.1 z.2) =
      F.subst (fun i => coordinates u i c) := by
  have hs : HasSubst (fun z : I × m × n => coordinates u z.1 z.2) :=
    hasSubst_of_constantCoeff_zero (fun _ => coordinates_zero u _ _)
  rw [injectCell,subst_comp_subst_apply (hasSubst_of_constantCoeff_zero (by intro i; simp)) hs]
  simp only [subst_X hs]

theorem scaled_pullback (t : I → ℂ_[p]) (G : MvPowerSeries (I × m × n) ℂ_[p]) :
    pullback (scaled t u) G =
      (rescale (fun z => t z.1) G).subst (fun z => coordinates u z.1 z.2) := by
  have hs : HasSubst (fun z : I × m × n => coordinates u z.1 z.2) :=
    hasSubst_of_constantCoeff_zero (fun _ => coordinates_zero u _ _)
  rw [pullback,rescale_eq_subst,subst_comp_subst_apply (HasSubst.smul_X _) hs]
  congr 1
  funext z
  rw [scaled_substitution]
  simp [MvPowerSeries.smul_eq_C_mul,subst_mul hs,subst_X hs]

theorem SectionExpansion.pull {t : I → ℂ_[p]} {G : MvPowerSeries (I × m × n) ℂ_[p]}
    (h : SectionExpansion U t G) :
    ∃ (k : ℕ) (V : Fin k → m × n → MvPowerSeries (Variables I m) ℂ_[p])
      (w : Fin k → valRingCp p), pullback (scaled t u) G =
        ∑ j, C (w j : ℂ_[p]) * ∏ c, V j c ∧
      ∀ j c, ThetaCell (U.subst (fun i => coordinates u i c)) (V j c) := by
  obtain ⟨k,V,w,he,ht⟩ := h
  refine ⟨k, fun j c => (V j c).subst (fun i => coordinates u i c), w,?_,
    fun j c => theta_subst (admissible_coordinates u c) (ht j c)⟩
  have hs : HasSubst (fun z : I × m × n => coordinates u z.1 z.2) :=
    hasSubst_of_constantCoeff_zero (fun _ => coordinates_zero u _ _)
  rw [scaled_pullback,he,← substAlgHom_apply hs,map_sum]
  simp only [map_mul,map_prod,substAlgHom_apply,subst_C,injectCell_subst]

end Colmez.Local.Good
