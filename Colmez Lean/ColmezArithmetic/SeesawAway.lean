import ColmezArithmetic.SeesawNeighbourCost

/-!
# Splitting off the quotient away from the gluing prime

On the standard source lattice consider the map sending a vector to
the part of its unitary transform away from the gluing prime. The
quotient by the preimage of the integral lattice indexes precisely the
remaining translations. We construct this quotient and its section.
The denominator comparison makes the quotient finite, and a complete
system of representatives at the gluing prime suffices for the full
neighboring lattice.
-/

noncomputable section

open New New.Space New.stdLattice Matrix Fintype

namespace Colmez.Seesaw

variable {E m : Type} [Field E] [CMType E] [Fintype m] [DecidableEq m]
    (g : Gf E m) (e : 𝔸f E)

/-- The transform of an integral vector, with its gluing component
removed. Here `e` is the projector at the auxiliary prime. -/
def awayMap : stdLattice E m →+ (m → 𝔸f E) :=
  AddMonoidHom.mk' (fun x ↦ (1-e) • (g.val.val *ᵥ x.val)) (by
    intro x y
    rw [AddSubgroup.coe_add, mulVec_add, smul_add])

/-- Classes of the transformed vectors modulo integral differences. -/
abbrev AwayClass := stdLattice E m ⧸ (stdLattice E m).comap (awayMap g e)

/-- A representative of the part of a neighboring class away from
the gluing prime. -/
def awayRep (q : AwayClass g e) : m → 𝔸f E := awayMap g e q.out

theorem away_eq (x y : stdLattice E m) :
    (x : AwayClass g e) = y ↔ awayMap g e x - awayMap g e y ∈ stdLattice E m := by
  rw [QuotientAddGroup.eq_iff_sub_mem, ← map_sub]
  rfl

theorem awayRep_add (i k : AwayClass g e) :
    awayRep g e (i+k) - (awayRep g e i + awayRep g e k) ∈ stdLattice E m := by
  unfold awayRep
  rw [← map_add, ← away_eq, QuotientAddGroup.mk_add]
  exact (i+k).out_eq'.trans (congrArg₂ (fun x y : AwayClass g e ↦ x + y) i.out_eq' k.out_eq').symm

theorem awayRep_separate (i k : AwayClass g e)
    (h : awayRep g e i - awayRep g e k ∈ stdLattice E m) : i = k := by
  have he := (away_eq g e i.out k.out).mpr h
  simpa only [Quotient.out_eq'] using he

theorem awayRep_off (he : e * e = e) (i : AwayClass g e) : e • awayRep g e i = 0 := by
  change e • (1-e) • (g.val.val *ᵥ i.out.val) = 0
  rw [smul_smul, mul_sub, mul_one, he, sub_self, zero_smul]

theorem awayRep_preimage (he : e ∈ Ô E) (i : AwayClass g e) :
    g⁻¹.val.val *ᵥ awayRep g e i ∈ stdLattice E m := by
  change g⁻¹.val.val *ᵥ (1-e) • (g.val.val *ᵥ i.out.val) ∈ stdLattice E m
  rw [mulVec_smul]
  exact smul_mem_stdLattice (sub_mem (one_mem _) he)
    (by simpa only [show g⁻¹.val.val *ᵥ g.val.val *ᵥ i.out.val = i.out.val from
      inv_smul_smul g i.out.val] using i.out.2)

variable (𝔪 : Modulus E)

theorem awayRep_denominator (h : IsIntMatrix (Ô E)
    ((star 𝔪.generator.val * (1-e)) • g.val.val)) (i : AwayClass g e) :
    star 𝔪.generator.val • awayRep g e i ∈ stdLattice E m := by
  change star 𝔪.generator.val • (1-e) • (g.val.val *ᵥ i.out.val) ∈ stdLattice E m
  rw [smul_smul, ← smul_mulVec]
  exact h.mulVec i.out.2

/-- Finiteness follows from the reduction of the cleared conjugate
coordinates. This needs no separately supplied enumeration. -/
theorem away_finite (h : IsIntMatrix (Ô E)
    ((star 𝔪.generator.val * (1-e)) • g.val.val)) : Finite (AwayClass g e) := by
  have hd (i : AwayClass g e) (j : m) :
      𝔪.generator.val * star (awayRep g e i j) ∈ Ô E := by
    simpa only [Pi.smul_apply, smul_eq_mul, star_mul', star_star] using
      star_mem_Ô (awayRep_denominator g e 𝔪 h i j)
  let r := fun i j ↦ 𝔪.reduction ⟨_, hd i j⟩
  have hinj : Function.Injective r := by
    intro i k hik
    apply awayRep_separate g e
    intro j
    have hh := (reduction_displacement 𝔪 _ _ (hd i j) (hd k j)).mp (congrFun hik j)
    simpa only [Pi.sub_apply, star_sub, star_star] using star_mem_Ô hh
  exact Finite.of_injective r hinj

variable {I : Type} (a : I → m → 𝔸f E)

/-- Membership in the neighboring lattice for the combined section. -/
theorem combined_mem (he : e ∈ Ô E)
    (hr : ∀ i, g⁻¹.val.val *ᵥ a i ∈ stdLattice E m) (r : I × AwayClass g e) :
    g⁻¹.val.val *ᵥ (a r.1 + awayRep g e r.2) ∈ stdLattice E m := by
  rw [mulVec_add]
  exact add_mem (hr r.1) (awayRep_preimage g e he r.2)

/-- The product of the gluing representatives and the away classes is
a complete system, with no stabilizer multiplicities. -/
theorem combined_unique (he : e ∈ Ô E) (hidem : e * e = e) (hea : ∀ i, e • a i = a i)
    (hrep : ∀ w ∈ stdLattice E m, ∃! i, e • (g.val.val *ᵥ w) - a i ∈ stdLattice E m)
    (w : m → 𝔸f E) (hw : w ∈ stdLattice E m) :
    ∃! r : I × AwayClass g e, g.val.val *ᵥ w - (a r.1 + awayRep g e r.2) ∈ stdLattice E m := by
  obtain ⟨i, hi, hui⟩ := hrep w hw
  let t : stdLattice E m := ⟨w, hw⟩
  let q : AwayClass g e := t
  have hq : (1-e) • (g.val.val *ᵥ w) - awayRep g e q ∈ stdLattice E m :=
    (away_eq g e t q.out).mp q.out_eq'.symm
  have hc : g.val.val *ᵥ w - (a i + awayRep g e q) ∈ stdLattice E m := by
    rw [sub_smul, one_smul] at hq
    convert add_mem hi hq using 1
    abel
  refine ⟨(i, q), hc, ?_⟩
  rintro ⟨i', q'⟩ h
  change g.val.val *ᵥ w - (a i' + awayRep g e q') ∈ stdLattice E m at h
  have hei : i' = i := hui _ (by
    simpa only [smul_sub, smul_add, hea, awayRep_off g e hidem, add_zero] using
      smul_mem_stdLattice he h)
  subst i'
  have heq : q' = q := by
    apply awayRep_separate g e
    convert sub_mem hc h using 1
    abel
  exact Prod.ext rfl heq

variable {n p : Type} [Fintype n] [DecidableEq n] [Fintype p] [DecidableEq p]
    {s : n → ℤˣ} {s₀ : m → ℤˣ} {V : Space E n s} {W : Space E m s₀}
    [WeilData E] (D : V.Splitting W p) (C : Matrix p m (𝔸f E))

/-- The finite zero term with its adapted real vector chosen by the
existence theorem for the given splitting. -/
def finiteProjection : 𝒮 V →L[ℂ] 𝒮 W :=
  adaptedProjection D (D.exists_isAdapted_and_frame_eq 1).choose

variable {A : Type*} [AddCommGroup A] [Module ℂ A] [Fintype I]

/-- The local cost, using only the representatives at the auxiliary
prime and integral matrix comparisons. The adapted real frame and the
quotient away from that prime are constructed in the proof. -/
theorem finite_projection_cost
    (hB : IsIntMatrix (Ô E) (frameLift D g C))
    (τ : n → 𝔸f E) (hτ : (frameLift D g C)ᴴ *ᵥ τ = 0)
    (z : (m → 𝔪.ResidueRing) → m → Ô E) (hz : ∀ t, 𝔪.reduction ∘ z t = t)
    (he : e ∈ Ô E) (hidem : e * e = e) (hstar : star e = e) (hea : ∀ i, e • a i = a i)
    (hr : ∀ i, g⁻¹.val.val *ᵥ a i ∈ stdLattice E m)
    (hrep : ∀ w ∈ stdLattice E m, ∃! i, e • (g.val.val *ᵥ w) - a i ∈ stdLattice E m)
    (haway : IsIntMatrix (Ô E) ((star 𝔪.generator.val * (1-e)) • g.val.val))
    (d : n → 𝔸f E)
    (hmatch : ∀ i j, ∃ u ∈ Ô E,
      star 𝔪.generator.val * neighbourMatrix D g C i j * (1-e) = u * d j)
    (L : 𝒮 W →ₗ[ℂ] A) :
    ∃ c ≠ (0 : ℂ), ∀ x : n → 𝔸f E, (∀ j, d j * x j ∈ Ô E) → e • x = 0 →
    ∃ b : (m → 𝔪.ResidueRing) → ℂ,
      (∀ t, IsIntegral ℤ ((card 𝔪.ResidueRing : ℂ)^card m * b t)) ∧
      (∀ σ : ℂ →+* ℂ, ∑ t, ‖σ (b t)‖ ≤ 1) ∧
      L (finiteProjection D (V.finHeisenbergOp τ (V.finHeisenbergOp x V.vacElem))) =
        c • ∑ t, b t • L (vacuumGlue W a
          (W.finHeisenbergOp (residueDisplacement 𝔪 (z t)) W.vacElem)) := by
  let := away_finite g e 𝔪 haway
  let := Fintype.ofFinite (AwayClass g e)
  exact neighbour_evaluation D g C _ (D.exists_isAdapted_and_frame_eq 1).choose_spec.1 hB τ hτ
    𝔪 z hz a (awayRep g e) (combined_mem g e a he hr) (combined_unique g e a he hidem hea hrep)
    (awayRep_denominator g e 𝔪 haway) (awayRep_add g e) (awayRep_separate g e)
    e hstar hea (awayRep_off g e hidem) d hmatch L

end Colmez.Seesaw
