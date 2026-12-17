import ColmezArithmetic.SeparationTateClass

/-!
# A finite set of polarized bottom multipliers

Take representatives among the actual polarized factors, first by
ideal class and then by the class of the residual real unit modulo
squares. A square of a real unit is its CM norm. This keeps all
target generators integral and congruent to one modulo four.
-/
noncomputable section
open New NumberField
open scoped Classical nonZeroDivisors
namespace Colmez.Vacuum.BottomFactor
variable {F : Type} [Field F] [CMType F]

private theorem norm_ratio {u v : realUnits F}
    (h : (u : realUnits F ⧸ (powMonoidHom (α := realUnits F) 2).range) = v)
    {r s : F} (hr : r ≠ 0) (hs : s ≠ 0) {a b c : F}
    (ha : a = r * star r * (u.val.val : F) * c)
    (hb : b = s * star s * (v.val.val : F) * c) :
    ∃ z : F, z ≠ 0 ∧ b = z * star z * a := by
  obtain ⟨w,hw⟩ := QuotientGroup.eq.mp h
  change w ^ 2 = u⁻¹ * v at hw
  have hv : v = u * w ^ 2 := by rw [hw,mul_inv_cancel_left]
  let d : F := w.val.val
  have hd : star d = d := congrArg (fun a : 𝓞 F => (a : F)) w.property
  have hd' : d ≠ 0 := by
    change (w.val.val : F) ≠ 0
    exact_mod_cast w.val.ne_zero
  have he : (v.val.val : F) = (u.val.val : F) * d ^ 2 := by
    rw [hv]
    rfl
  refine ⟨s * d / r, div_ne_zero (mul_ne_zero hs hd') hr, ?_⟩
  rw [ha,hb,he,star_div₀,star_mul',hd]
  have hr' := star_ne_zero.mpr hr
  field_simp

/-- The same finite set works over every stage and for every type
induced from this bottom field. Each member is an actual generator. -/
theorem finite_choice (F : Type) [Field F] [CMType F] :
    ∃ U : Finset F, (∀ t ∈ U, ∃ y : BottomFactor F, (y.t : F) = t) ∧
      ∀ x : BottomFactor F, ∃ (y : BottomFactor F) (z : F), (y.t : F) ∈ U ∧ z ≠ 0 ∧
        (y.t : F) = z * star z * x.t := by
  let cls (x : BottomFactor F) := ClassGroup.mk0 x.b
  let rep (c : Set.range cls) : BottomFactor F := c.property.choose
  let base (x : BottomFactor F) := rep ⟨cls x,x,rfl⟩
  have hbase (x : BottomFactor F) : cls (base x) = cls x :=
    (show cls x ∈ Set.range cls from ⟨x,rfl⟩).choose_spec
  choose r hr u hu using fun x : BottomFactor F => class_relation (base x) x (hbase x)
  let H := (powMonoidHom (α := realUnits F) 2).range
  have : H.FiniteIndex := Subgroup.finiteIndex_range_powMonoidHom_of_fg _ (by decide : 2 ≠ 0)
  let tag (x : BottomFactor F) := (cls x, (u x : realUnits F ⧸ H))
  let pick (c : Set.range tag) : BottomFactor F := c.property.choose
  let val (c : Set.range tag) : F := (pick c).t
  let _ : Fintype (Set.range tag) := Fintype.ofFinite _
  refine ⟨Finset.univ.image val,?_,fun x => ?_⟩
  · intro t ht
    obtain ⟨c,_,rfl⟩ := Finset.mem_image.mp ht
    exact ⟨pick c,rfl⟩
  · let c : Set.range tag := ⟨tag x,x,rfl⟩
    let y := pick c
    have e : tag x = tag y := c.property.choose_spec.symm
    have hb : base x = base y := congrArg rep (Subtype.ext (congrArg Prod.fst e))
    obtain ⟨z,hz,he⟩ := norm_ratio (b := (y.t : F)) (u := u x) (v := u y) (congrArg Prod.snd e) (hr x)
      (hr y) (hu x) (by rw [hb]; exact hu y)
    exact ⟨y,z,Finset.mem_image.mpr ⟨c,Finset.mem_univ _,rfl⟩,hz,he⟩

end Colmez.Vacuum.BottomFactor
