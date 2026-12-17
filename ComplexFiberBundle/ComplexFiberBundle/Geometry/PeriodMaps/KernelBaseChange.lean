import Mathlib.LinearAlgebra.TensorProduct.Tower

noncomputable section

open LinearMap
open scoped TensorProduct

namespace ComplexFiberBundle.Geometry.PeriodMaps.DirectImage.RealPeriod.Cohomology

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {A B V M W N : Type*} [CommRing A] [CommRing B] [Algebra A B]
  [AddCommGroup V] [Module A V] [AddCommGroup M] [Module A M]
  [AddCommGroup W] [Module B W] [AddCommGroup N] [Module B N]

/-- Scalar extension commutes with the kernel of a split epimorphism.
The matrix-free formula uses the specified semilinear maps on each factor,
so the induced isomorphism is independent of the chosen splitting. -/
theorem kernelBaseChange (c : V →ₗ[A] M) (d : W →ₗ[B] N)
    (split : ∃ s : M →ₗ[A] V, Function.RightInverse s c)
    (p : V →ₛₗ[algebraMap A B] W) (q : M →ₛₗ[algebraMap A B] N)
    (comm : ∀ x, q (c x) = d (p x))
    (P : B ⊗[A] V ≃ₗ[B] W) (Q : B ⊗[A] M ≃ₗ[B] N)
    (hp : ∀ b x, P (b ⊗ₜ[A] x) = b • p x)
    (hq : ∀ b x, Q (b ⊗ₜ[A] x) = b • q x) :
    ∃ L : B ⊗[A] ker c ≃ₗ[B] ker d,
      ∀ b x, (L (b ⊗ₜ[A] x)).val = b • p x.val := by
  obtain ⟨s,hs⟩ := split
  let r : V →ₗ[A] ker c :=
    (LinearMap.id - s.comp c).codRestrict (ker c) (fun x => by
      change c (x - s (c x)) = 0
      rw [map_sub,hs (c x),sub_self])
  let i : B ⊗[A] ker c →ₗ[B] B ⊗[A] V := (ker c).subtype.baseChange B
  let t := r.baseChange B
  have hi (b : B) (x : ker c) : i (b ⊗ₜ[A] x) = b ⊗ₜ[A] x.val := rfl
  have hti : Function.LeftInverse t i := by
    intro z
    induction z using TensorProduct.inductionOn with
    | tmul b x =>
      have h : r x.val = x := by
        apply Subtype.ext
        change x.val - s (c x.val) = x.val
        rw [show c x.val = 0 from x.property,map_zero,sub_zero]
      rw [hi,show t (b ⊗ₜ[A] x.val) = b ⊗ₜ[A] r x.val from r.baseChange_tmul _ _,h]
    | add x y hx hy => rw [map_add,map_add,hx,hy]
  have hit (z : B ⊗[A] V) :
      i (t z) = z - s.baseChange B (c.baseChange B z) := by
    induction z using TensorProduct.inductionOn with
    | tmul b x =>
      rw [show t (b ⊗ₜ[A] x) = b ⊗ₜ[A] r x from r.baseChange_tmul _ _,hi,
        LinearMap.baseChange_tmul,LinearMap.baseChange_tmul]
      exact TensorProduct.tmul_sub b x (s (c x))
    | add x y hx hy => rw [map_add,map_add,hx,hy,map_add,map_add,add_sub_add_comm]
  have hcomm (z : B ⊗[A] V) : Q (c.baseChange B z) = d (P z) := by
    induction z using TensorProduct.inductionOn with
    | tmul b x => rw [LinearMap.baseChange_tmul,hq,hp,map_smul,comm]
    | add x y hx hy => rw [map_add,map_add,map_add,map_add,hx,hy]
  have hker (z : B ⊗[A] ker c) : P (i z) ∈ ker d := by
    rw [LinearMap.mem_ker,← hcomm]
    suffices c.baseChange B (i z) = 0 by rw [this,map_zero]
    induction z using TensorProduct.inductionOn with
    | tmul b x =>
      rw [hi,LinearMap.baseChange_tmul,show c x.val = 0 from x.property,
        TensorProduct.tmul_zero]
    | add x y hx hy => rw [map_add,map_add,hx,hy,zero_add]
  let L := (P.toLinearMap.comp i).codRestrict (ker d) hker
  have hL : Function.Bijective L := by
    constructor
    · intro x y h
      exact hti.injective (P.injective (congrArg Subtype.val h))
    intro y
    obtain ⟨z,hz⟩ := P.surjective y.val
    have hc : c.baseChange B z = 0 := by
      apply Q.injective
      rw [hcomm,hz,map_zero]
      exact y.property
    refine ⟨t z,Subtype.ext ?_⟩
    change P (i (t z)) = y.val
    rw [hit,hc,map_zero,sub_zero,hz]
  refine ⟨LinearEquiv.ofBijective L hL,fun b x => ?_⟩
  change P (i (b ⊗ₜ[A] x)) = b • p x.val
  rw [hi,hp]

end ComplexFiberBundle.Geometry.PeriodMaps.DirectImage.RealPeriod.Cohomology
end
