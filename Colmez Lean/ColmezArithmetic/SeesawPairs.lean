import ColmezArithmetic.SeesawTerminal
import ColmezArithmetic.SeesawDescent
import ColmezArithmetic.SeesawLattices
import Lib.Weil.Periods.Equivariant

/-!
# Unrestricted coefficients on the adelic row

For two consecutive steps it suffices to evaluate their nested integral
on the definite subgroup, with an input of the form `sourceFn`. The
induction propagates that calculation to the entire Bessel group and
makes no assumption about support, the choice of finite representatives,
or trace vanishing. Updating the last point then gives the functional
used by the split-vanishing argument.
-/

noncomputable section

open New New.Grading New.Space NumberField Function Matrix

namespace Colmez.Seesaw

variable {E : Type} [Field E] [CMType E] [WeilData E] (R : AnalyticRow E)

/-- Two unrestricted successive unfoldings at a point of the definite
block in the outgoing Bessel orbit. -/
def AnalyticRow.pairOn (ξ : ∀ i, GInf E (R.signs i)) (y : ∀ i, Gf E (R.Y i))
    (j : ℕ) (hj : 2*(j+1) ≤ R.len)
    (W : (R.grading (2*j) (by omega)).besselGroup → ℂ)
    (g : G E (1 : (R.X (2*(j+1)) ⊕ Unit) → ℤˣ)) : ℂ :=
  let Y := R.grading (2*j) (by omega)
  let Y' := R.grading (2*j+1) (by omega)
  let Y'' := R.grading (2*(j+1)) hj
  let W' := fun r : Y'.besselGroup ↦
    Y.unfoldStep Y' (R.char (2*j)) (R.movedDatum ξ y (2*j)) W
      (r.val * (ξ (2*j+1), y (2*j+1)))
  Y'.unfoldStep Y'' (R.char (2*j+1)) (R.movedDatum ξ y (2*j+1)) W'
    (Y''.inclX g * (ξ (2*(j+1)), y (2*(j+1))))

variable {U : ℕ → Type*} [∀ i, AddCommGroup (U i)] [∀ i, Module ℂ (U i)]
    {κ : ℕ → InfinitePlace E → ℕ → ℕ} {e : ℕ → InfinitePlace E → ℤ}
    (F : ∀ j, U j →ₗ[ℂ] AlgForm (R.X (2*j) ⊕ Unit) (κ j) (e j))
    (L : ∀ j, (∀ i, Gf E (R.Y i)) → U j →ₗ[ℂ] U (j+1))
    (t₀ : (WeylIndex (R.X 0 ⊕ Unit) (κ 0) → ℂ) →ₗ[ℂ] ℂ)

/-- The incoming form used throughout the induction. -/
def firstCoefficient (φ : U 0) :=
  (R.grading 0 (Nat.zero_le _)).sourceFn t₀ (F 0 φ)

/-- At every nonterminal even step the new covector is chosen before
the entire tuple of finite points and before the initial form. -/
theorem even_stage_coefficient (ho : Odd R.len)
    (hpair : ∀ j (hj : 2*(j+1) ≤ R.len) ξ
      (t : (WeylIndex (R.X (2*j) ⊕ Unit) (κ j) → ℂ) →ₗ[ℂ] ℂ),
      ∃ t' : (WeylIndex (R.X (2*(j+1)) ⊕ Unit) (κ (j+1)) → ℂ) →ₗ[ℂ] ℂ,
        ∀ y v g, R.pairOn ξ y j hj ((R.grading (2*j) (by omega)).sourceFn t (F j v)) g =
          algFormCoeff 1 t' (F (j+1) (L j y v)) g) :
    ∀ j (hj : 2*j ≤ R.len) (ξ : ∀ i, GInf E (R.signs i)),
      ∃ t : (WeylIndex (R.X (2*j) ⊕ Unit) (κ j) → ℂ) →ₗ[ℂ] ℂ, ∀ y φ,
        (withSource R (firstCoefficient R F t₀ φ)).unfoldStageOn ξ y (2*j) hj =
          (R.grading (2*j) hj).sourceFn t (F j (chain L y j φ)) := by
  intro j hj ξ
  induction j with
  | zero => exact ⟨t₀, fun _ _ ↦ rfl⟩
  | succ j ih =>
    obtain ⟨t, ht⟩ := ih (by omega)
    obtain ⟨t', ht'⟩ := hpair j hj ξ t
    refine ⟨t', fun y φ ↦ ?_⟩
    have hs : Odd (R.len - 2*(j+1)) := by
      obtain ⟨n, hn⟩ := ho
      exact ⟨n - (j+1), by omega⟩
    have hsrc : (R.grading 0 (Nat.zero_le _)).IsEquivariant (firstCoefficient R F t₀ φ) :=
      isEquivariant_sourceFn _ (by simpa using ho) _ _
    refine IsEquivariant.eq_sourceFn (row_equivariant
      (withSource R (firstCoefficient R F t₀ φ)) ξ y hsrc (2*(j+1)) hj) hs ?_
    intro g
    have h := ht' y (chain L y j φ) g
    rw [← ht y φ] at h
    exact h


/-- Updating the outgoing coordinate recovers the unrestricted
functional needed in `row_vanishes_at_split`. In particular, that
functional is independent of the original source vector. -/
theorem even_stage_levi (ho : Odd R.len)
    (hrow : ∀ j (hj : 2*j ≤ R.len) (ξ : ∀ i, GInf E (R.signs i)),
      ∃ t : (WeylIndex (R.X (2*j) ⊕ Unit) (κ j) → ℂ) →ₗ[ℂ] ℂ, ∀ y φ,
        (withSource R (firstCoefficient R F t₀ φ)).unfoldStageOn ξ y (2*j) hj =
          (R.grading (2*j) hj).sourceFn t (F j (chain L y j φ))) :
    ∀ (ξ : ∀ i, GInf E (R.signs i)) (y : ∀ i, Gf E (R.Y i))
      (k : ℕ) (hk : k+1 ≤ R.len), Odd (R.len - (k+1)) →
      ∀ (g : G E (1 : (R.X (k+1) ⊕ Unit) → ℤˣ)) (a : GInf E (R.signs (k+1)))
        (x : Gf E (R.Y (k+1))), ∃ c : U (k / 2 + 1) →ₗ[ℂ] ℂ, ∀ φ,
      (withSource R (firstCoefficient R F t₀ φ)).unfoldStage ξ y k (by change k ≤ R.len; omega)
          (R.grading (k+1) hk) ((R.grading (k+1) hk).inclX g * (a, x)) =
        c (chain L (update y (k+1) x) (k / 2 + 1) φ) := by
  intro ξ y k hk hs
  obtain ⟨j, rfl⟩ : ∃ j, k = 2*j+1 := by
    obtain ⟨n, hn⟩ := ho
    obtain ⟨m, hm⟩ := hs
    exact ⟨k/2, by omega⟩
  intro g a x
  rw [show (2*j+1)/2 = j by omega]
  obtain ⟨t, ht⟩ := hrow (j+1) hk (update ξ (2*j+1+1) a)
  refine ⟨(LinearMap.proj g).comp ((algFormCoeff 1 t).comp (F (j+1))), fun φ ↦ ?_⟩
  let Y := R.grading (2*(j+1)) hk
  let S := withSource R (firstCoefficient R F t₀ φ)
  have h := congrFun (ht (update y (2*j+1+1) x) φ) ⟨Y.inclX g, Y.inclX_mem_besselGroup g⟩
  rw [sourceFn_inclX] at h
  change S.unfoldStageOn (update ξ (2*j+1+1) a) (update y (2*j+1+1) x)
      (2*j+1+1) hk _ = _ at h
  rw [AnalyticRow.unfoldStageOn, row_update S ξ y a x (2*j+1) _ (by omega),
    update_self, update_self] at h
  simp only [AnalyticRow.movedDatum, update_of_ne (by omega : 2*j+1 ≠ 2*j+1+1)] at h
  exact h


section Last

variable (ξ : ∀ i, GInf E (R.signs i)) (y : ∀ i, Gf E (R.Y i))

/-- First integral of the final pair. Its target is still in the
lattice row, so the target point occurs as an unrestricted translate. -/
def AnalyticRow.beforeLast (j k : ℕ) (hk : k ≤ R.len) (he : 2*j+1 = k)
    (W : (R.grading (2*j) (by omega)).besselGroup → ℂ) :
    (R.grading k hk).besselGroup → ℂ := by
  subst k
  exact fun r ↦ (R.grading (2*j) (by omega)).unfoldStep (R.grading (2*j+1) hk)
    (R.char (2*j)) (R.movedDatum ξ y (2*j)) W (r.val * (ξ (2*j+1), y (2*j+1)))

theorem beforeLast_unfold (j k : ℕ) (hk : k ≤ R.len) (he : 2*j+1 = k)
    (W : (R.grading 0 (Nat.zero_le _)).besselGroup → ℂ) :
    R.beforeLast ξ y j k hk he ((withSource R W).unfoldStageOn ξ y (2*j)
      (by change 2*j ≤ R.len; omega)) =
      (withSource R W).unfoldStageOn ξ y k hk := by
  subst k
  rfl

variable {X X₀ : Type} [Fintype X] [DecidableEq X] [Fintype X₀] [DecidableEq X₀]
    (Y : Grading (R.space (R.len+1)) R.N X₀ (R.len - (R.len+1)))

/-- The outgoing argument of the last pair is the group variable itself.
There is no additional compact cut or terminal translate. -/
def AnalyticRow.finalPair (j : ℕ) (hj : 2*j+1 = R.len)
    (W : (R.grading (2*j) (by omega)).besselGroup → ℂ) : G E (R.signs (R.len+1)) → ℂ :=
  (R.grading R.len le_rfl).unfoldStep Y (R.char R.len) (R.movedDatum ξ y R.len)
    (R.beforeLast ξ y j R.len le_rfl hj W)

/-- One local identity for the last pair together with the preceding
even-stage coefficient supplies the hypothesis of `terminal_row_pairing`.
The initial vector need not satisfy any trace equation. -/
theorem final_stage_coefficient (j : ℕ) (hj : 2*j+1 = R.len)
    {σ : R.Y (R.len+1) ⊕ Unit ≃ X}
    (hσ : (1 : X → ℤˣ) ∘ σ = R.signs (R.len+1) ⊕ᵥ 1)
    {κ' : InfinitePlace E → ℕ → ℕ} {e' : InfinitePlace E → ℤ}
    (ψ : U (j+1) → AlgForm X κ' e')
    (hrow : ∀ ξ : ∀ i, GInf E (R.signs i),
      ∃ t : (WeylIndex (R.X (2*j) ⊕ Unit) (κ j) → ℂ) →ₗ[ℂ] ℂ, ∀ y φ,
        (withSource R (firstCoefficient R F t₀ φ)).unfoldStageOn ξ y (2*j)
            (by change 2*j ≤ R.len; omega) =
          (R.grading (2*j) (by omega)).sourceFn t (F j (chain L y j φ)))
    (hlast : ∀ ξ (t : (WeylIndex (R.X (2*j) ⊕ Unit) (κ j) → ℂ) →ₗ[ℂ] ℂ),
      ∃ u : (WeylIndex X κ' → ℂ) →ₗ[ℂ] ℂ, ∀ y v h,
        R.finalPair ξ y Y j hj ((R.grading (2*j) (by omega)).sourceFn t (F j v)) (Y.inclX h) =
          algFormCoeff 1 u (ψ (L j y v)) (G.blockEmb hσ (Y.inclX h, 1))) :
    ∀ ξ : ∀ i, GInf E (R.signs i), ∃ u : (WeylIndex X κ' → ℂ) →ₗ[ℂ] ℂ,
      ∀ (y : ∀ i, Gf E (R.Y i)) φ h,
      (withSource R (firstCoefficient R F t₀ φ)).unfoldStage ξ y R.len le_rfl Y (Y.inclX h) =
        algFormCoeff 1 u (ψ (chain L y (j+1) φ)) (G.blockEmb hσ (Y.inclX h, 1)) := by
  intro ξ
  obtain ⟨t, ht⟩ := hrow ξ
  obtain ⟨u, hu⟩ := hlast ξ t
  refine ⟨u, fun y φ h ↦ ?_⟩
  have h₁ := hu y (chain L y j φ) h
  rw [← ht y φ, AnalyticRow.finalPair, beforeLast_unfold] at h₁
  exact h₁

end Last

end Colmez.Seesaw
