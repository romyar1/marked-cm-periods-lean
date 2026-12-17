import ColmezArithmetic.SeparationExpansionPower

/-!
# Composition of the line isomorphisms in the tower

We keep the local coefficient of each comparison. The composition
argument adapts Axiom Math, revision c578e9b1, Apache 2.0,
`Lib/Shimura/ThetaGroup.lean` 241–269. The power construction
generalizes the square in `New/Derivatives/Vacuum/CubicalLineComparison.lean`
56–73 to arbitrary degree and two different covers.
-/
noncomputable section
open New New.Variety New.LineBundle NumberField CategoryTheory AlgebraicGeometry CommRingCat PointFn
open scoped Classical
namespace Colmez.Vacuum

namespace Line
variable {X Y : Scheme.{0}} {I J K : Type}
    {L : LineBundle X I} {M : LineBundle X J} {N : LineBundle X K}
    {u : I × J → PointFn X} {v : J × K → PointFn X}

set_option maxHeartbeats 750000 in
lemma compose (hu : (L.mul M.inv).IsFrame u) (hv : (M.mul N.inv).IsFrame v) :
    ∃ w : I × K → PointFn X, (L.mul N.inv).IsFrame w ∧
      ∀ (i : I) (j : J) (k : K) (B : CommRingCat) (t : Spec B ⟶ X),
        LandsIn t (L.opens i) → LandsIn t (M.opens j) → LandsIn t (N.opens k) →
        w (i,k) B t = u (i,j) B t * v (j,k) B t := by
  let T : LineBundle X J := LineBundle.mk M.opens 1 M.cover
  let R := L.mul N.inv
  have h : ((R.mul T.inv).pull (𝟙 X)).IsFrame
      fun ((i,k),j) => u (i,j) * v (j,k) := by
    simp [T,R,IsFrame,IsSection,IsRegularOn] at hu hv ⊢
    refine ⟨⟨?_,?_⟩,?_⟩
    · intro i k j A B φ t hi hk hj
      rw [hu.1.1 i j φ t hi hj,hv.1.1 j k φ t hj hk]
    · intro i k j i' k' j' A t hi hk hj hi' hk' hj'
      rw [hu.1.2 i j i' j' A t hi hj hi' hj',hv.1.2 j k j' k' A t hj hk hj' hk']
      have hx := M.transition_mul_transition hj hj'
      linear_combination (L.transition i i' A t * N.transition k' k A t *
        u (i',j') A t * v (j',k') A t) * hx
    · intro i k j A t hi hk hj
      exact ⟨hu.2 i j A t hi hj,hv.2 j k A t hj hk⟩
  have ht : T.IsFrame 1 := by simp [T,IsFrame,IsSection,IsRegularOn]
  obtain ⟨w,_,he,hw⟩ := exists_section_mul (𝟙 X) h.1 ht.1 (h_fibre := by simp)
  refine ⟨w,hw h ht,fun i j k B t hi hj hk => ?_⟩
  simpa using he (i,k) j B t (by simp [R,hi,hk]) (by simpa [T] using hj)

lemma inverse (hu : (L.mul M.inv).IsFrame u) :
    (M.mul L.inv).IsFrame (fun ij B t => Ring.inverse (u ij.swap B t)) := by
  apply hu.inv.comp_of_le Prod.swap
  · rintro ⟨i,j⟩
    simp [inf_comm]
  · rintro ⟨i,j⟩ ⟨k,l⟩ B t _ _
    simp [mul_comm]

lemma tensor (hu : (L.mul M.inv).IsFrame u) (n : ℕ) :
    ((L.pow n).mul (M.pow n).inv).IsFrame
      (fun j R t => ∏ a : Fin n, u (j.1 a,j.2 a) R t) := by
  have land (j) (R : CommRingCat) (t : Spec R ⟶ X)
      (ht : LandsIn t (((L.pow n).mul (M.pow n).inv).opens j)) (a : Fin n) :
      LandsIn t ((L.mul M.inv).opens (j.1 a,j.2 a)) :=
    landsIn_inf.mpr ⟨(landsIn_iInf _).mp (landsIn_inf.mp ht).1 a,
      (landsIn_iInf _).mp (landsIn_inf.mp ht).2 a⟩
  refine ⟨⟨fun j R S g t ht => ?_,fun j k R t hj hk => ?_⟩,fun j R t hj => ?_⟩
  · rw [map_prod]
    exact Finset.prod_congr rfl fun a _ => hu.1.1 _ g t (land _ _ _ ht a)
  · change (∏ a : Fin n, u _ R t) = (((L.pow n).mul (M.pow n).inv).transition j k R t) * _
    simp only [mul_transition,inv_transition,LineBundle.pow,pi_transition,Pi.mul_apply,
      Finset.prod_apply,← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun a _ => hu.1.2 _ _ R t (land _ _ _ hj a) (land _ _ _ hk a)
  · exact IsUnit.prod_univ_iff.mpr fun a => hu.2 _ R t (land _ _ _ hj a)

lemma pull (hu : (L.mul M.inv).IsFrame u) (f : Y ⟶ X) :
    ((L.pull f).mul (M.pull f).inv).IsFrame (fun j R t => u j R (t ≫ f)) := by
  simpa [IsFrame,IsSection,IsRegularOn] using hu.pull f

lemma pull_power {n : ℕ} {w : I × (Fin n → J) → PointFn X}
    (hw : (L.mul (M.pow n).inv).IsFrame w) (f : Y ⟶ X) :
    ((L.pull f).mul ((M.pull f).pow n).inv).IsFrame (fun j R t => w j R (t ≫ f)) := by
  simpa [IsFrame,IsSection,IsRegularOn,LineBundle.pow,landsIn_iInf] using pull hw f

end Line
end Colmez.Vacuum
