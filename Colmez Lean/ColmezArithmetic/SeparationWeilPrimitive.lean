import ColmezArithmetic.SeparationWeilRatio

/-!
# A primitive integral section generates the direct image

It is enough to compare arbitrary sections analytically on a single
complex fibre. The only integral check is nonvanishing on the closed
fibres, where points with values in arbitrary test rings suffice.
-/
noncomputable section
open New New.Arakelov New.Space New.Variety NumberField CategoryTheory AlgebraicGeometry CommRingCat
open scoped Classical
namespace Colmez.Vacuum.SectionLine
variable {L : Type} [Field L] [NumberField L] {A : Over (Spec (of (𝓞 L)))}
    [IsAbelianScheme A] {I : Type} {M : LineBundle A.left I} {σ : L →+* ℂ}
    {s : M.H0 (𝓞 L)}

def Primitive (s : M.H0 (𝓞 L)) : Prop :=
  ∀ P : Ideal (𝓞 L), P.IsMaximal →
    ∃ (R : CommRingCat) (p : Spec R ⟶ A.left) (i : I),
      (∀ r ∈ P, (Spec.preimage (p ≫ A.hom)).hom r = 0) ∧ s.val i R p ≠ 0

omit [NumberField L] [IsAbelianScheme A] in
theorem Primitive.ne_zero (hs : Primitive s) : s ≠ 0 := by
  obtain ⟨P,hP,_⟩ := Ideal.exists_le_maximal (⊥ : Ideal (𝓞 L)) bot_ne_top
  obtain ⟨R,p,i,_,hne⟩ := hs P hP
  exact fun he => hne (he ▸ rfl)

private theorem mem_of_eval {R S : Type} [CommRing R] [CommRing S] {P : Ideal R}
    (hP : P.IsMaximal) (b : R →+* S) (hb : ∀ r ∈ P, b r = 0)
    {v : S} (hv : v ≠ 0) {a : R} (h : b a * v = 0) : a ∈ P := by
  let J : Ideal R :=
    { carrier := {r | b r * v = 0}
      zero_mem' := by simp
      add_mem' := by
        intro r t hr ht
        change b (r + t) * v = 0
        rw [map_add,add_mul,show b r * v = 0 from hr,show b t * v = 0 from ht,add_zero]
      smul_mem' := by
        intro r t ht
        change b (r * t) * v = 0
        rw [map_mul,mul_assoc,show b t * v = 0 from ht,mul_zero] }
  have hj : J ≠ ⊤ := by
    intro he
    have h1 : b 1 * v = 0 := show (1 : R) ∈ J by simp [he]
    exact hv (by simpa using h1)
  have he : P = J := hP.eq_of_le hj fun r hr => show b r * v = 0 by rw [hb r hr,zero_mul]
  rw [he]
  exact h

omit [NumberField L] [IsAbelianScheme A] in
theorem Primitive.reduction (hs : Primitive s) (t : M.H0 (𝓞 L))
    (P : Ideal (𝓞 L)) (hP : P.IsMaximal) (d a : 𝓞 L)
    (h : d • t = a • s) (hd : d ∈ P) : a ∈ P := by
  obtain ⟨R,p,i,hb,hne⟩ := hs P hP
  apply mem_of_eval hP _ hb hne
  have he := congrArg (fun v : M.H0 (𝓞 L) => v.val i R p) h
  change (Spec.preimage (p ≫ A.hom)).hom d * t.val i R p =
    (Spec.preimage (p ≫ A.hom)).hom a * s.val i R p at he
  rw [← he,hb d hd,zero_mul]

theorem Primitive.basis (hs : Primitive s)
    (h : ∀ t : M.H0 (𝓞 L), ∃ c, Proportional σ s t c) :
    ∃ b : Module.Basis Unit (𝓞 L) (M.H0 (𝓞 L)), b () = s := by
  let f : 𝓞 L →ₗ[𝓞 L] M.H0 (𝓞 L) := LinearMap.id.smulRight s
  have hi : Function.Injective f := by
    apply (injective_iff_map_eq_zero f).mpr
    intro r hr
    by_contra hn
    exact hs.ne_zero (cancel σ r hn (hr.trans (smul_zero r).symm))
  have ho : Function.Surjective f := by
    intro t
    obtain ⟨c,hc⟩ := h t
    obtain ⟨a,ha⟩ := span_of_survives (K := L) s t (cancel σ) (hs.reduction t) (hc.clear hs.ne_zero)
    exact ⟨a,ha.symm⟩
  let e := LinearEquiv.ofBijective f ⟨hi,ho⟩
  refine ⟨(Module.Basis.singleton Unit (𝓞 L)).map e,?_⟩
  simpa using (show e 1 = s from one_smul (𝓞 L) s)

end Colmez.Vacuum.SectionLine
