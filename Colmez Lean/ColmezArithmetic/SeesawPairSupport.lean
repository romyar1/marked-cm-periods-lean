import ColmezArithmetic.SeesawRestricted

/-!
# Transfer of the terminal residue action on unrestricted pairs

Update just the last finite and real arguments, apply the coefficient
formula there, then transport the scalar through the earlier lifts.
The last outgoing action fixes that coefficient when its datum splits.
-/
noncomputable section
open New New.Grading New.Space NumberField Function
namespace Colmez.Seesaw

variable {E : Type} [Field E] [CMType E] [WeilData E] (R : AnalyticRow E)
    {M H : ℕ → Type} [∀ i, AddCommGroup (M i)] [∀ i, Module ℂ (M i)]
    (W : ∀ j (hj : 2*j ≤ R.len), H j → M j → (R.grading (2*j) hj).besselGroup → ℂ)
    (L : ∀ j, (∀ i, Gf E (R.Y i)) → M j →ₗ[ℂ] M (j+1))
    (T : ∀ j, FinPlace E → Module.End ℂ (M j)) (P : Finset (FinPlace E))
    {U : Type} [AddCommGroup U] [Module ℂ U] (T₀ : FinPlace E → Module.End ℂ U) (f : U → M 0)

theorem invariant_of_even (t₀ : H 0) (ho : Odd R.len) (he : R.EvenOn W L t₀)
    (h₀ : ∀ w ∈ P, ∀ φ, f (T₀ w φ) = T 0 w (f φ))
    (hc : ∀ j, 2*(j+1) ≤ R.len → ∀ w ∈ P, ∀ y v, L j y (T j w v) = T (j+1) w (L j y v))
    (hf : ∀ j (hj : 2*(j+1) ≤ R.len), ∀ w ∈ P, ∀ y,
      (R.grading (2*(j+1)) hj).LatticeSplitsAt w (y (2*(j+1))) → ∀ v,
        T (j+1) w (L j y v) = L j y v) :
    R.SplitInvariant P T₀ (fun φ ↦ W 0 (by simp) t₀ (f φ)) := by
  intro ξ y k hk hs
  obtain ⟨j,rfl⟩ : ∃ j, k = 2*j+1 := by
    obtain ⟨n,hn⟩ := ho
    obtain ⟨m,hm⟩ := hs
    exact ⟨k/2,by omega⟩
  intro w hw g a x hsp φ
  let Y := R.grading (2*(j+1)) hk
  let y' := update y (2*j+1+1) x
  have hx : Y.LatticeSplitsAt w (y' (2*(j+1))) := by
    change Y.LatticeSplitsAt w (update y (2*j+1+1) x (2*j+1+1))
    rw [update_self]
    exact hsp
  have hc' : chain L y' (j+1) (f (T₀ w φ)) = chain L y' (j+1) (f φ) := by
    rw [h₀ w hw, chain_equivariant L T y' w (j+1) (fun i hi ↦ hc i (by omega) w hw y')]
    exact hf j hk w hw y' hx (chain L y' j (f φ))
  obtain ⟨t,ht⟩ := he (j+1) hk (update ξ (2*j+1+1) a)
  have eq (v : M 0) :
      (withSource R (W 0 (by simp) t₀ v)).unfoldStage ξ y (2*j+1) (Nat.le_of_succ_le hk)
          Y (Y.inclX g * (a,x)) =
        W (j+1) hk t (chain L y' (j+1) v) ⟨Y.inclX g,Y.inclX_mem_besselGroup g⟩ := by
    let S := withSource R (W 0 (by simp) t₀ v)
    have h := congrFun (ht (update y (2*j+1+1) x) v) ⟨Y.inclX g,Y.inclX_mem_besselGroup g⟩
    change S.unfoldStageOn (update ξ (2*j+1+1) a) (update y (2*j+1+1) x)
      (2*j+1+1) hk _ = _ at h
    rw [AnalyticRow.unfoldStageOn, row_update S ξ y a x (2*j+1) _ (by omega),
      update_self, update_self] at h
    simp only [AnalyticRow.movedDatum, update_of_ne (by omega : 2*j+1 ≠ 2*j+1+1)] at h
    exact h
  refine (eq (f φ)).trans (Eq.trans ?_ (eq (f (T₀ w φ))).symm)
  rw [hc']

end Colmez.Seesaw
