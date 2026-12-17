import ComplexFiberBundle.Geometry.HodgeVariation.FiberwiseHolomorphicComparison
import ComplexFiberBundle.Geometry.HodgeVariation.ActualModelPullback

noncomputable section

open Filter NonlinearHodge.PaperGeometry NzLean.VariationNonabelianHodgeStructure
open scoped Manifold Topology

namespace ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.BundleTypes.AllModels

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

universe u v w l

/-- A charted realization of a quotient set. The chosen manifold may
live in a different universe from the original space. -/
structure Realization (X : Type*) where
  M : ComplexManifold.{l}
  link : M.carrier ≃ X

namespace Realization
variable {X Y U B : Type*}
    (A : Realization.{l} X) (T : Realization.{l} U)
    (C : Realization.{l} Y) (V : Realization.{l} B)
    (p : X → U) (q : Y → B) (φ : U → B)

def read (A : Realization.{l} X) (C : Realization.{l} Y) (f : X → Y) :
    A.M.carrier → C.M.carrier :=
  fun x => C.link.symm (f (A.link x))

def Hol (A : Realization.{l} X) (C : Realization.{l} Y) (f : X → Y) : Prop :=
  MDifferentiable 𝓘(ℂ,A.M.model) 𝓘(ℂ,C.M.model) (A.read C f)

def Submersive (A : Realization.{l} X) (C : Realization.{l} Y) (f : X → Y) : Prop :=
  A.Hol C f ∧ ∀ x, Function.Surjective
    (mfderiv 𝓘(ℂ,A.M.model) 𝓘(ℂ,C.M.model) (A.read C f) x)

variable (e : X ≃ {z : Y × U // q z.1 = φ z.2})

abbrev PairSet := {z : C.M.carrier × T.M.carrier //
  C.read V q z.1 = T.read V φ z.2}

def translate : PairSet T C V q φ ≃ {z : Y × U // q z.1 = φ z.2} :=
  (C.link.prodCongr T.link).subtypeEquiv (fun _ =>
    V.link.symm.injective.eq_iff)

def paired : A.M.carrier ≃ PairSet T C V q φ :=
  (A.link.trans e).trans (translate T C V q φ).symm

theorem paired_val (x : A.M.carrier) :
    (paired A T C V q φ e x).val =
      (C.link.symm (e (A.link x)).val.1,T.link.symm (e (A.link x)).val.2) := rfl

def vertical (t : T.M.carrier)
    (y : {y : C.M.carrier // C.read V q y = T.read V φ t}) : A.M.carrier :=
  (paired A T C V q φ e).symm ⟨(y.val,t),y.property⟩

def VerticallyHolomorphic : Prop :=
  ∀ t (y : {y : C.M.carrier // C.read V q y = T.read V φ t}),
    HolomorphicInAmbientChartsAt C.M.model A.M.model y.val (vertical A T C V q φ e t y)
      (vertical A T C V q φ e t)

def InverseHolomorphic : Prop :=
  ∀ z : PairSet T C V q φ,
    HolomorphicInProductChartsAt C.M.model T.M.model A.M.model z.val
      ((paired A T C V q φ e).symm z) (paired A T C V q φ e).symm

/-- Apply the fiberwise inverse theorem to the specified identification.
No new inverse is chosen on a smooth fiber. -/
theorem inverse (hbase : ∀ x, (e x).val.2 = p x)
    (hp : A.Submersive T p) (hq : C.Submersive V q)
    (hφ : T.Hol V φ) (he : A.Hol C (fun x => (e x).val.1))
    (hi : VerticallyHolomorphic A T C V q φ e) :
    InverseHolomorphic A T C V q φ e := by
  let f := paired A T C V q φ e
  let P := A.read T p
  let Q := C.read V q
  let H := A.read C (fun x => (e x).val.1)
  let L := T.read V φ
  have base (x : A.M.carrier) : (f x).val.2 = P x := congrArg T.link.symm (hbase _)
  have hcomm (x : A.M.carrier) : Q (H x) = L (P x) := by
    rw [← base]
    exact (f x).property
  have left (z : PairSet T C V q φ) : H (f.symm z) = z.val.1 :=
    congrArg (fun a => a.val.1) (f.apply_symm_apply z)
  have right (z : PairSet T C V q φ) : P (f.symm z) = z.val.2 :=
    (base (f.symm z)).symm.trans (congrArg (fun a => a.val.2) (f.apply_symm_apply z))
  let k (t : T.M.carrier) : {x // P x = t} ≃ {y // Q y = L t} := {
    toFun := fun x => ⟨H x.val,(hcomm x.val).trans (congrArg L x.property)⟩
    invFun := fun y => ⟨vertical A T C V q φ e t y,right ⟨(y.val,t),y.property⟩⟩
    left_inv := by
      intro x
      apply Subtype.ext
      exact f.symm_apply_eq.mpr (Subtype.ext (Prod.ext rfl (x.property.symm.trans (base x.val).symm)))
    right_inv := fun y => Subtype.ext (left ⟨(y.val,t),y.property⟩) }
  obtain ⟨j,hj,_,_,_,hj'⟩ := fiberwiseHolomorphicComparison A.M T.M C.M V.M P Q L H
    hp.1 hp.2 hq.1 hq.2 hφ he hcomm (fun t => ⟨k t,fun _ => rfl,hi t⟩)
  have eq : j = f := by
    apply Equiv.ext
    intro x
    exact Subtype.ext ((hj x).trans (Prod.ext rfl (base x).symm))
  rw [eq] at hj'
  exact hj'

end Realization

end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.BundleTypes.AllModels
end
