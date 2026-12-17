import New.Reduction.Lattices.Colength

/-!
# Determinant clearing over a valuation ring

The diagonal argument and the iteration adapt Axiom Math,
New/UpperBound/Divisibility/ColengthAtLevel.lean, lines 35–49 and
251–265, revision c578e9b1, Apache 2.0. The coordinates live on the
dual lattice, so no finite generation of the ambient space is needed.
-/
noncomputable section
open New Matrix Finset
open scoped Classical Matrix
namespace Colmez.Terminal
variable {R H I : Type} [CommRing R] [IsDomain R] [ValuationRing R]
    [AddCommGroup H] [Module R H] [Fintype I] (P Q : Submodule R H)

theorem colength_test (a : R) (w : I → ℕ) (u : I → Q →ₗ[R] R)
    (h : ∀ z : Q, (∀ i, a ^ w i ∣ u i z) → (z : H) ∈ P) :
    ColengthDvd Q P (a ^ ∑ i, w i) := by
  let A := Matrix.diagonal fun i => a ^ w i
  have hd : ColengthDvd (⊤ : Submodule R (I → R)) (LinearMap.range A.mulVecLin)
      (a ^ ∑ i, w i) :=
    ColengthDvd.of_det_dvd (A := A) (by simp [A,prod_pow_eq_pow_sum]) le_rfl
  have hu : ColengthDvd (⊤ : Submodule R Q) (P.comap Q.subtype) (a ^ ∑ i, w i) := by
    refine hd.comap (LinearMap.pi u) (by simp) ?_
    rintro z _ ⟨v,hv⟩
    refine h z fun i => ⟨v i,?_⟩
    simpa [A,mulVec_diagonal] using (congrFun hv i).symm
  refine hu.map Q.subtype ?_ ?_
  · exact le_trans (by simp) le_sup_left
  · exact Submodule.map_comap_le _ _

omit [IsDomain R] [ValuationRing R] in
theorem colength_steps {a : R} (h : ColengthDvd Q P a) (U : Module.End R H)
    (hU : ∀ z ∈ P, U z ∈ Q) (t : ℕ) :
    ColengthDvd Q (P.comap (U ^ t)) (a ^ (t+1)) := by
  induction t with
  | zero =>
    rw [pow_zero,zero_add,pow_one]
    exact h.comap .id (fun _ hz => hz) fun _ _ hz => hz
  | succ t ih =>
    rw [pow_succ a]
    refine ih.trans (h.comap (U ^ (t+1)) (fun z hz => ?_) fun _ _ h => h)
    change (U ^ (t+1)) z ∈ Q
    rw [pow_succ', mul_apply_eq_comp]
    exact hU _ hz

end Colmez.Terminal
