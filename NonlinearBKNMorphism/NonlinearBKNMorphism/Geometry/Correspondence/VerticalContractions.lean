import NonlinearBKNMorphism.Geometry.Correspondence.HolomorphicFields
import NonlinearBKNMorphism.Geometry.Correspondence.VaryingContractions

/-!
# Vertical tensors tested against constant coordinate vectors

A tensor over a holomorphic map contracts a base field to a vector field
on the total space. In a pair of charts one can test holomorphicity on
constant vectors. For a vertical tensor the same test suffices for
commutation, since the differential of a pulled back coefficient vanishes
on every vertical vector.
-/

noncomputable section
open Filter Set VectorField NonlinearHodge.PaperGeometry
open scoped Manifold Topology

namespace NonlinearBKNMorphism.VerticalContractions

open HolomorphicFields

local notation "J(" Y ")" => 𝓘(ℂ, ComplexManifold.model Y)
variable (X S : ComplexManifold.{0}) (f : ComplexManifold.HolomorphicMap X S)
  (θ : X.carrier → S.model →L[ℂ] X.model)

/-- The projection in the two chosen charts. -/
def projected (p : X.carrier) (s : S.carrier) (z : X.model) : S.model :=
  chartAt S.model s (f ((chartAt X.model p).symm z))

/-- Local tensor, using the chart differential on the output and the
inverse chart differential on the input. -/
def coeff (p : X.carrier) (s : S.carrier) (z : X.model) : S.model →L[ℂ] X.model :=
  let x := (chartAt X.model p).symm z
  let A : X.model →L[ℂ] X.model := mfderiv J(X) J(X) (chartAt X.model p) x
  let B : S.model →L[ℂ] S.model :=
    mfderiv J(S) J(S) (chartAt S.model s).symm (chartAt S.model s (f x))
  A.comp ((θ x).comp B)

theorem coeff_apply (p : X.carrier) (s : S.carrier) (z : X.model) (b : S.model) :
    coeff X S f θ p s z b =
      let x := (chartAt X.model p).symm z
      mfderiv J(X) J(X) (chartAt X.model p) x (θ x
        (mfderiv J(S) J(S) (chartAt S.model s).symm (chartAt S.model s (f x)) b)) := rfl

/-- Holomorphicity tested on coordinate vectors in pairs of charts. -/
def Holomorphic : Prop :=
  ∀ p s z, z ∈ (chartAt X.model p).target →
    f ((chartAt X.model p).symm z) ∈ (chartAt S.model s).source →
    ∀ b, DifferentiableAt ℂ (fun y => coeff X S f θ p s y b) z

/-- Commutation for constant arguments in base coordinates. -/
def Commute : Prop :=
  ∀ p s z, z ∈ (chartAt X.model p).target →
    f ((chartAt X.model p).symm z) ∈ (chartAt S.model s).source →
    ∀ a b, lieBracket ℂ (fun y => coeff X S f θ p s y a)
      (fun y => coeff X S f θ p s y b) z = 0

/-- The field obtained by contracting with a field on the base. -/
def contract (v : HiggsMorphisms.Field S) : HiggsMorphisms.Field X :=
  fun x => θ x (v (f x))

private theorem chart_cancel (Y : ComplexManifold.{0}) (p x : Y.carrier)
    (hx : x ∈ (chartAt Y.model p).source) (b : Y.model) :
    mfderiv J(Y) J(Y) (chartAt Y.model p).symm (chartAt Y.model p x)
      (mfderiv J(Y) J(Y) (chartAt Y.model p) x b) = b :=
  ((mdifferentiable_chart (I := J(Y)) p).mfderiv hx).symm_apply_apply b

section Charts

variable (p : X.carrier) (s : S.carrier) (z : X.model)
  (hz : z ∈ (chartAt X.model p).target)
  (hs : f ((chartAt X.model p).symm z) ∈ (chartAt S.model s).source)
include hz hs

theorem differentiableAt_projected :
    DifferentiableAt ℂ (projected X S f p s) z := by
  have hc := (mdifferentiable_chart (I := J(X)) p).mdifferentiableAt_symm hz
  have hd := (mdifferentiable_chart (I := J(S)) s).mdifferentiableAt hs
  exact (hd.comp z ((f.holomorphic _).comp z hc)).differentiableAt

/-- Local formula for contraction holds on a neighborhood, so may also
be used to compute derivatives and brackets. -/
theorem inChart_contract (v : HiggsMorphisms.Field S) :
    inChart X p (contract X S f θ v) =ᶠ[𝓝 z]
      fun y => coeff X S f θ p s y (inChart S s v (projected X S f p s y)) := by
  let c := chartAt X.model p
  let d := chartAt S.model s
  have hn := (f.holomorphic (c.symm z)).continuousAt.preimage_mem_nhds
    (d.open_source.mem_nhds hs)
  filter_upwards [(c.continuousAt_symm hz).preimage_mem_nhds hn] with y hy
  have hy' : f (c.symm y) ∈ d.source := hy
  unfold projected
  rw [coeff_apply,inChart_apply S v s _ hy']
  dsimp only
  erw [chart_cancel S s _ hy']
  rfl

/-- Coordinate form of the verticality equation. -/
theorem projected_vertical
    (hvert : ∀ x b, mfderiv J(X) J(S) f x (θ x b) = 0) (b : S.model) :
    fderiv ℂ (projected X S f p s) z (coeff X S f θ p s z b) = 0 := by
  let c := chartAt X.model p
  let d := chartAt S.model s
  let x := c.symm z
  let u : S.model := mfderiv J(S) J(S) d.symm (d (f x)) b
  have hc := (mdifferentiable_chart (I := J(X)) p).mdifferentiableAt_symm hz
  have hd := (mdifferentiable_chart (I := J(S)) s).mdifferentiableAt hs
  have hf := f.holomorphic x
  have h := mfderiv_comp z hd (hf.comp z hc)
  rw [mfderiv_eq_fderiv,mfderiv_comp z hf hc] at h
  have hi : mfderiv J(X) J(X) c.symm z (coeff X S f θ p s z b) = θ x u := by
    have k := chart_cancel X p x (c.map_target hz) (θ x u)
    have e : c x = z := c.right_inv hz
    rw [e] at k
    exact k
  refine (congrArg (fun A : TangentSpace J(X) z →L[ℂ] TangentSpace J(S) (d (f x)) =>
    A (coeff X S f θ p s z b)) h).trans ?_
  change mfderiv J(S) J(S) d (f x) (mfderiv J(X) J(S) f x
    (mfderiv J(X) J(X) c.symm z (coeff X S f θ p s z b))) = 0
  rw [hi,hvert,map_zero]

theorem differentiableAt_inChart (hhol : Holomorphic X S f θ) (v : HiggsMorphisms.Field S)
    (hv : DifferentiableAt ℂ (inChart S s v) (projected X S f p s z)) :
    DifferentiableAt ℂ (inChart X p (contract X S f θ v)) z :=
  (VaryingContractions.differentiableAt (Φ := coeff X S f θ p s)
    (differentiableAt_projected X S f p s z hz hs) (hhol p s z hz hs) hv).congr_of_eventuallyEq
      (inChart_contract X S f θ p s z hz hs v)

theorem lieBracket_inChart
    (hvert : ∀ x b, mfderiv J(X) J(S) f x (θ x b) = 0)
    (hhol : Holomorphic X S f θ) (hcomm : Commute X S f θ)
    (v w : HiggsMorphisms.Field S)
    (hv : DifferentiableAt ℂ (inChart S s v) (projected X S f p s z))
    (hw : DifferentiableAt ℂ (inChart S s w) (projected X S f p s z)) :
    lieBracket ℂ (inChart X p (contract X S f θ v))
      (inChart X p (contract X S f θ w)) z = 0 := by
  have h := inChart_contract X S f θ p s z hz hs
  rw [(h v).lieBracket_vectorField_eq (h w)]
  exact VaryingContractions.lieBracket_zero (Φ := coeff X S f θ p s)
    (differentiableAt_projected X S f p s z hz hs) (hhol p s z hz hs)
    (projected_vertical X S f θ p s z hz hs hvert) (hcomm p s z hz hs) hv hw

end Charts

/-- Reduction of holomorphicity on every open set to constant vectors. -/
theorem holomorphic (hhol : Holomorphic X S f θ)
    (O : Set S.carrier) (hO : IsOpen O) (v : HiggsMorphisms.Field S)
    (hv : MDifferentiableOn J(S) J(S).tangent
      (fun s => (⟨s,v s⟩ : TangentBundle J(S) S.carrier)) O) :
    MDifferentiableOn J(X) J(X).tangent
      (fun x => (⟨x,θ x (v (f x))⟩ : TangentBundle J(X) X.carrier)) (f ⁻¹' O) := by
  apply (HolomorphicFields.mdifferentiableOn_iff X (contract X S f θ v)
    (hO.preimage f.holomorphic.continuous)).mpr
  intro p z hz hx
  let s := f ((chartAt X.model p).symm z)
  have hs := mem_chart_source S.model s
  exact differentiableAt_inChart X S f θ p s z hz hs hhol v
    ((HolomorphicFields.mdifferentiableAt_iff S v s s hs).mp
      (hv.mdifferentiableAt (hO.mem_nhds hx)))

/-- Commutation on every open set follows from the bracket of the frozen
fields. The verticality hypothesis kills the terms involving the
differentials of the two base fields. -/
theorem commutation
    (hvert : ∀ x b, mfderiv J(X) J(S) f x (θ x b) = 0)
    (hhol : Holomorphic X S f θ) (hcomm : Commute X S f θ)
    (O : Set S.carrier) (hO : IsOpen O) (v w : HiggsMorphisms.Field S)
    (hv : MDifferentiableOn J(S) J(S).tangent
      (fun s => (⟨s,v s⟩ : TangentBundle J(S) S.carrier)) O)
    (hw : MDifferentiableOn J(S) J(S).tangent
      (fun s => (⟨s,w s⟩ : TangentBundle J(S) S.carrier)) O)
    (x : X.carrier) (hx : f x ∈ O) :
    mlieBracket J(X) (fun y => θ y (v (f y))) (fun y => θ y (w (f y))) x = 0 := by
  let c := chartAt X.model x
  let s := f x
  have hcx := mem_chart_source X.model x
  have hz := c.map_source hcx
  have hs := mem_chart_source S.model s
  have hs' : f (c.symm (c x)) ∈ (chartAt S.model s).source := by rw [c.left_inv hcx]; exact hs
  have hπ : projected X S f x s (c x) = chartAt S.model s s := by
    change chartAt S.model s (f (c.symm (c x))) = _
    rw [c.left_inv hcx]
  have ho : f ⁻¹' O ∈ 𝓝 x := (hO.preimage f.holomorphic.continuous).mem_nhds hx
  apply (mdifferentiable_chart (I := J(X)) x).mfderiv_injective hcx
  rw [map_zero]
  refine (bracket_inChart X (contract X S f θ v) (contract X S f θ w) x x hcx
    ((holomorphic X S f θ hhol O hO v hv).mdifferentiableAt ho)
    ((holomorphic X S f θ hhol O hO w hw).mdifferentiableAt ho)).trans ?_
  apply lieBracket_inChart X S f θ x s (c x) hz hs' hvert hhol hcomm v w
  · rw [hπ]
    exact (HolomorphicFields.mdifferentiableAt_iff S v s s hs).mp
      (hv.mdifferentiableAt (hO.mem_nhds hx))
  · rw [hπ]
    exact (HolomorphicFields.mdifferentiableAt_iff S w s s hs).mp
      (hw.mdifferentiableAt (hO.mem_nhds hx))

/-- The Higgs object of a holomorphic submersion with a vertical tensor
satisfying the two coordinate tests. -/
def object (hsurj : Function.Surjective f)
    (hsub : ∀ x, Function.Surjective (mfderiv J(X) J(S) f x))
    (hvert : ∀ x b, mfderiv J(X) J(S) f x (θ x b) = 0)
    (hhol : Holomorphic X S f θ) (hcomm : Commute X S f θ) : HiggsMorphisms.Object S where
  total := X
  projection := f
  surj := hsurj
  submersive := hsub
  theta := θ
  vertical := hvert
  holomorphic := holomorphic X S f θ hhol
  commutation := commutation X S f θ hvert hhol hcomm

end NonlinearBKNMorphism.VerticalContractions
