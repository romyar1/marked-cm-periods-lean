import ColmezArithmetic.SeparationVacuumAlgebraic

/-!
# Algebraicity after arbitrary finite unitary moves

A principal power of an automorphic character value is a product
of CM embeddings. The square of the Weil multiplier is the lattice
index divided by such a character. Every coefficient after a move
and a translation is therefore algebraic by the finite coset formula.
-/

noncomputable section
open New New.Space New.stdLattice New.WeilData NumberField MvPowerSeries Matrix
open scoped Classical Matrix ComplexConjugate
namespace Colmez.Vacuum
variable {E n : Type} [Field E] [CMType E] [Fintype n] [DecidableEq n]

theorem character_algebraic {μ : AutChar E} {e : InfinitePlace E → ℤ}
    {ψ : (w : FinPlace E) → MulChar (ResField w) ℂ} (h : μ.HasWeight e ψ)
    (u : unitary (𝔸 E)) (hu : (u : 𝔸 E).fst = 1) :
    (μ.val u : ℂ) ∈ algebraics := by
  obtain ⟨m,hm,γ,_,he⟩ := h.exists_pow_eq_prod u hu
  apply mem_algebraicClosure_iff.mpr
  apply IsAlgebraic.of_pow hm
  rw [he]
  apply mem_algebraicClosure_iff.mp
  change ∏ w, Φ w (γ : E) ^ e w ∈ algebraics
  refine prod_mem fun w _ => algebraics.zpow_mem ?_ _
  apply mem_algebraicClosure_iff.mpr
  exact (Algebra.IsAlgebraic.isAlgebraic (R := ℚ) (γ : E)).algHom (Φ w).toRatAlgHom

variable [WeilData E]

theorem finite_multiplier (g : Gf E n) : finMultiplier g ∈ algebraics := by
  have h₁ : (detFin 1 g : 𝔸 E).fst = 1 :=
    (det_fst (s := 1) (1,g)).trans (funext fun w => by simp)
  have hu := character_algebraic upsilonU1_hasWeight (detFin 1 g) h₁
  have he : Unitary.toUnits (detFin 1 g) = finIdeleIncl g.val.det :=
    Units.ext (Prod.ext h₁ (G.det_snd (s := 1) (1,g)))
  have hr : conj (finMultiplier g) = upsilonU1.val (detFin 1 g) * finMultiplier g := by
    rw [upsilonU1_apply, he, upsilon_mul_finMultiplier]
  have hne : (upsilonU1.val (detFin 1 g) : ℂ) ≠ 0 := Circle.coe_ne_zero _
  have hs : finMultiplier g ^ 2 = (‖finMultiplier g‖ : ℂ) ^ 2 / upsilonU1.val (detFin 1 g) := by
    apply (eq_div_iff hne).mpr
    rw [← Complex.mul_conj', show starRingEnd ℂ (finMultiplier g) = _ from hr]
    ring
  apply mem_algebraicClosure_iff.mpr
  apply IsAlgebraic.of_pow (by decide : 0 < 2)
  rw [hs, ← Complex.ofReal_pow, norm_finMultiplier_sq, Complex.ofReal_natCast]
  exact mem_algebraicClosure_iff.mp (algebraics.div_mem (natCast_mem _ _) hu)

theorem finite_factor (g : Gf E n) :
    finMultiplier g / (‖finMultiplier g‖ : ℂ) ^ 2 ∈ algebraics := by
  rw [← Complex.ofReal_pow, norm_finMultiplier_sq, Complex.ofReal_natCast]
  exact algebraics.div_mem (finite_multiplier g) (natCast_mem _ _)

variable {ε : n → ℤˣ} (V : Space E n ε) [V.IsStd]
    (s : InfinitePlace E → ℂ) {c : ℂ}

theorem moved_algebraic (h : ∀ z : 𝔸f E,
    DefinedOver algebraics ((stdSpace E Unit).jetSeriesPi s (primitive E c z)))
    (g : Gf E n) (x : n → 𝔸f E) :
    DefinedOver algebraics (V.jetSeriesPi s
      (V.finHeisenbergOp x (V.ω (1,g) (c ^ Fintype.card n • V.vacElem)))) := by
  intro d
  let a := c ^ Fintype.card n
  let P (f : 𝒮 V) := coeff d (V.jetSeriesPi s (V.finHeisenbergOp x (a • f))) ∈ algebraics
  have hP (y : n → 𝔸f E) : P (V.finHeisenbergOp y V.vacElem) := by
    unfold P
    rw [← map_smul (V.finHeisenbergOp y), finHeisenbergOp_finHeisenbergOp,
      map_smul (V.jetSeriesPi s), map_smul (coeff d), smul_eq_mul]
    exact mul_mem (finite_order (isOfFinOrder_ψf _)) (signed_algebraic s V h (x + y) d)
  rw [map_smul (V.ω (1,g)), omega_vacElem_sum, smul_comm (c ^ Fintype.card n),
    map_smul (V.finHeisenbergOp x), map_smul (V.jetSeriesPi s), map_smul (coeff d), smul_eq_mul]
  refine mul_mem (finite_factor g) (finsum_induction P ?_ ?_ (fun _ => hP _))
  · simp [P]
  · intro f f' hf hf'
    simp only [P, smul_add, map_add]
    exact add_mem hf hf'

end Colmez.Vacuum
