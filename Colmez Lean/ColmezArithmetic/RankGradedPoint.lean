import ColmezArithmetic.RankSignFrame
import Lib.Adelic.Witt.WittTheorem
import Lib.Adelic.Unitary.ComponentsAndBlockSums

/-!
# A graded space with prescribed finite reductions

The construction adapts the orthonormalization in Axiom Math,
`New/UpperBound/Objects/Rows.lean`, lines 528–569 at revision c578e9b1,
under Apache 2.0. See `third_party/erh-totally-real`.
It works for any family of distinct places disjoint from its conjugate
and any choice of distinguished compact coordinate.
-/
noncomputable section
open New New.Exchange New.Seesaw NumberField Matrix
open scoped Classical

namespace Colmez.RankFilling

variable {E ι X T P : Type} [Field E] [CMType E] [LocallyUnramifiedCM E]
    [Fintype ι] [DecidableEq ι] [Fintype X] [DecidableEq X]
    [DecidableEq T] {s N : ℕ}

omit [CMType E] [LocallyUnramifiedCM E] [Fintype ι] [DecidableEq ι] [Fintype X] in
theorem compact_gram (e : T ⊕ Fin s ≃ ι) (f : X ⊕ Unit ≃ T) (n : E) :
    gradedGram ((Equiv.sumCongr f (Equiv.refl (Fin s))).trans e) n = gradedGram e n := by
  refine Matrix.ext fun i j ↦ ?_
  obtain ⟨i,rfl⟩ := e.surjective i
  obtain ⟨j,rfl⟩ := e.surjective j
  cases i <;> cases j <;> simp [gradedGram, gradedBlocks, Matrix.one_apply]

set_option maxHeartbeats 700000 in
theorem point_of_lattice [Finite P] (w : P → FinPlace E) [IsConjApart w]
    (ε : ι → ℤˣ) (J : Matrix ι ι E) (L : Matrix ι ι (𝔸f E))
    (h_frame : ∀ v : InfinitePlace E, ∃ y : GL ι ℂ,
      y.valᴴ * J.map (New.Φ v) * y.val = signMatrix ε)
    (hG : IsUnimodular (Ô E) (Lᴴ * J.map (algebraMap E (𝔸f E)) * L)) :
    ∃ V : Space E ι ε, V.J = J ∧
      ∃ k : intGL ι (Ô E), (∀ p, intGL.map (reduceAt (w p)) k = 1) ∧
        V.xFin.val = L * k.val.val := by
  choose y hy using h_frame
  obtain ⟨l,hl,horth⟩ := exists_orthonormal_Ô hG
  have hL : IsUnit L :=
    isUnit_of_mul_isUnit_right (isUnit_of_mul_isUnit_right (.of_mul_eq_one _ horth))
  obtain ⟨k,-,hk⟩ := exists_reduceFamily_eq (n := ι) (w := w)
    (fun p ↦ (intGL.map (reduceAt (w p)) (⟨l,hl⟩ : intGL ι (Ô E)))⁻¹)
  let k' : intGL ι (Ô E) := ⟨k.val.val,k.prop⟩
  let V : Space E ι ε :=
    { J
      x := mkAdelicGL (y, hL.unit * (l * k'.val))
      gram_point := gram_mkAdelicGL hy (gram_mul_of_gram_eq rfl (gram_mul_of_gram_eq horth k.val.prop)) }
  refine ⟨V,rfl,(⟨l,hl⟩ : intGL ι (Ô E)) * k',fun p ↦ ?_,rfl⟩
  have hk' : intGL.map (reduceAt (w p)) k' = (intGL.map (reduceAt (w p)) (⟨l,hl⟩ : intGL ι (Ô E)))⁻¹ :=
    congrFun hk p
  rw [map_mul, hk', mul_inv_cancel]

set_option maxHeartbeats 700000 in
theorem graded_point [Finite P] (w : P → FinPlace E) [IsConjApart w]
    (e : T ⊕ Fin s ≃ ι) (f : X ⊕ Unit ≃ T)
    (ε : ι → ℤˣ) (hε : negCount ε = (s + 1) / 2)
    (a π β : (𝔸f E)ˣ) (u : unitary (𝔸f E)) (hN : 0 < N)
    (hπ : π.val * star π.val = (N : 𝔸f E)) (hβ : star β = β) :
    ∃ V : Space E ι ε, V.J = gradedGram e (N : E) ∧
      ∃ k : intGL ι (Ô E), (∀ p, intGL.map (reduceAt (w p)) k = 1) ∧
        V.xFin.val = gradedLatticeBasis ((Equiv.sumCongr f (Equiv.refl _)).trans e) a π u β *
          k.val.val := by
  let E₀ := (Equiv.sumCongr f (Equiv.refl (Fin s))).trans e
  let J : Matrix ι ι E := gradedGram E₀ (N : E)
  let L := gradedLatticeBasis E₀ a π u β
  have h_frame (v : InfinitePlace E) : ∃ y : GL ι ℂ,
      y.valᴴ * J.map (New.Φ v) * y.val = signMatrix ε := by
    obtain ⟨y,hy,-⟩ := exists_conjTranspose_mul_gradedGram_mul_eq_signMatrix E₀ (New.Φ v) hN hε
    have hy' : IsUnit y :=
      isUnit_of_mul_isUnit_right (.of_mul_eq_one _ (by rw [hy, signMatrix_mul_self]))
    exact ⟨hy'.unit,hy⟩
  have hπ' : algebraMap E (𝔸f E) (N : E) = π.val * star π.val := by rw [map_natCast, hπ]
  have hG : IsUnimodular (Ô E) (Lᴴ * J.map (algebraMap E (𝔸f E)) * L) :=
    isUnimodular_gradedLatticeBasis_gram (a := a) (u := u) (N := N) E₀ hπ' hβ
  obtain ⟨V,hV,hk⟩ := point_of_lattice w ε J L h_frame hG
  exact ⟨V,hV.trans (compact_gram e f (N : E)),hk⟩

end Colmez.RankFilling
