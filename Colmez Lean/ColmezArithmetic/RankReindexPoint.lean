import ColmezArithmetic.RankGradedPoint

/-!
# Relabelling the finite point of a graded space

Both the integral correction and all its congruences survive the
change to Bessel coordinates. The length of the string may be
identified by an arithmetic equality.
-/
noncomputable section
open New NumberField Matrix
open scoped Classical

namespace Colmez.RankFilling

variable {E ι ι' X T P : Type} [Field E] [CMType E]
    [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι']
    [DecidableEq X] {s s' : ℕ}

def reindexIntegral (e : ι ≃ ι') (k : intGL ι (Ô E)) : intGL ι' (Ô E) :=
  ⟨reindexGL e k.val, mem_intGL.mpr ⟨fun i j ↦
      (mem_intGL.mp k.prop).1 (e.symm i) (e.symm j), fun i j ↦
      (mem_intGL.mp k.prop).2 (e.symm i) (e.symm j)⟩⟩

theorem reindexIntegral_map (e : ι ≃ ι') (k : intGL ι (Ô E)) (v : FinPlace E) :
    intGL.map (reduceAt v) (reindexIntegral e k) =
      reindexGL e (intGL.map (reduceAt v) k) := by
  exact Units.ext (Matrix.ext fun _ _ ↦ rfl)

theorem reindex_point (w : P → FinPlace E)
    (d : T ⊕ Fin s ≃ ι) (f : X ⊕ Unit ≃ T) (e : ι ≃ ι') (hs : s' = s)
    {ε : ι → ℤˣ} (V : Space E ι ε)
    (a π β : (𝔸f E)ˣ) (u : unitary (𝔸f E))
    (hp : ∃ k : intGL ι (Ô E), (∀ p, intGL.map (reduceAt (w p)) k = 1) ∧
      V.xFin.val = gradedLatticeBasis ((Equiv.sumCongr f (Equiv.refl _)).trans d) a π u β *
        k.val.val) :
    ∃ k : intGL ι' (Ô E), (∀ p, intGL.map (reduceAt (w p)) k = 1) ∧
      (V.reindex e rfl).xFin.val =
        gradedLatticeBasis ((Equiv.sumCongr f (Equiv.refl _)).trans
          (((Equiv.sumCongr (Equiv.refl T) (finCongr hs)).trans d).trans e)) a π u β *
            k.val.val := by
  subst s'
  obtain ⟨k,hk,hx⟩ := hp
  refine ⟨reindexIntegral e k, fun p ↦ ?_, ?_⟩
  · rw [reindexIntegral_map, hk, map_one]
  · change V.xFin.val.submatrix e.symm e.symm = _
    rw [hx, ← Matrix.submatrix_mul_equiv _ _ _ e.symm _]
    congr 1
    have he : Equiv.sumCongr (Equiv.refl T) (finCongr (rfl : s = s)) = Equiv.refl _ := by
      ext i
      cases i <;> rfl
    rw [he]
    rfl

end Colmez.RankFilling
