import ColmezArithmetic.ExtensionBaseGenerator

/-!
# Two simultaneous generators

The conductor is common to both Lie lattices. One unit-lifting extension
therefore suffices for both generators and their two saturated Hodge lines.
-/
noncomputable section
open NumberField Module New.Colmez
open scoped Classical Pointwise
namespace Colmez.Generator
variable {E L : Type} [Field E] [NumberField E] [Field L] [NumberField L]
    {n : ℕ} (e : Fin n → E →ₐ[ℚ] L) (X Y : HodgeChart L n)

set_option maxHeartbeats 1200000 in
theorem global_pair (hi : Function.Injective e)
    (hX : CyclicFrame e X.lattice) (hY : CyclicFrame e Y.lattice)
    (pX : ∃ b, Projects X.lattice b) (pY : ∃ b, Projects Y.lattice b) :
    ∃ (T : Type) (_ : Field T) (_ : NumberField T) (_ : Algebra L T),
      GlobalCyclic (label e T) (X.extend T).lattice ∧
      GlobalCyclic (label e T) (Y.extend T).lattice := by
  obtain ⟨c,hc0,hc⟩ := conductor e hi
  obtain ⟨m,hm,d,hcop,hd⟩ := common X.lattice (act e) X.fg hX.stable hX.cyclic c hc0
  obtain ⟨m',hm',d',hcop',hd'⟩ := common Y.lattice (act e) Y.fg hY.stable hY.cyclic c hc0
  obtain ⟨b,hb⟩ := pX
  obtain ⟨b',hb'⟩ := pY
  choose a ha using hb.all m hm
  choose a' ha' using hb'.all m' hm'
  let r : Fin n ⊕ Fin n → 𝓞 L := Sum.elim a a'
  have hr : ∀ j, IsCoprime (r j) c := Sum.rec
    (coprime e X.lattice hb hcop hd ha) (coprime e Y.lattice hb' hcop' hd' ha')
  obtain ⟨T,_,_,_,u,hu,hv⟩ := UnitLift.simultaneous c hc0 r hr
  let f := (algebraMap L T).toRatAlgHom
  exact ⟨T,inferInstance,inferInstance,inferInstance,
    corrected e X.lattice hb hc hm hcop hd ha (u := u ∘ Sum.inl)
      (fun i => hu (.inl i)) (fun i => hv (.inl i)) _
      (X.extend_frame T hX f rfl).stable (X.extend_lattice T),
    corrected e Y.lattice hb' hc hm' hcop' hd' ha' (u := u ∘ Sum.inr)
      (fun i => hu (.inr i)) (fun i => hv (.inr i)) _
      (Y.extend_frame T hY f rfl).stable (Y.extend_lattice T)⟩

end Colmez.Generator
