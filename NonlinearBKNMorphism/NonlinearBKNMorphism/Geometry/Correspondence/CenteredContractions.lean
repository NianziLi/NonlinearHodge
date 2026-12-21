import NonlinearBKNMorphism.Geometry.Correspondence.VerticalContractions

/-!
# Testing vertical Higgs tensors in the two centered charts

At a point of the total space it suffices to use its own chart and
the chart centered at its image. First contract the tensor with a
base field differentiable at the image. Then take the base fields with
constant components in an arbitrary chart to recover all chart tests.
-/

noncomputable section
open Filter Set VectorField NonlinearHodge.PaperGeometry
open scoped Manifold Topology

namespace NonlinearBKNMorphism.VerticalContractions

open HolomorphicFields

local notation "J(" Y ")" => 𝓘(ℂ, ComplexManifold.model Y)
variable (X S : ComplexManifold.{0}) (f : ComplexManifold.HolomorphicMap X S)
  (θ : X.carrier → S.model →L[ℂ] X.model)

/-- Holomorphicity at the center, tested on constant base vectors. -/
def CenteredHolomorphic : Prop :=
  ∀ x b, DifferentiableAt ℂ (fun y => coeff X S f θ x (f x) y b) (chartAt X.model x x)

/-- Commutation of the constant-coordinate contractions at the center. -/
def CenteredCommute : Prop :=
  ∀ x a b, lieBracket ℂ (fun y => coeff X S f θ x (f x) y a)
    (fun y => coeff X S f θ x (f x) y b) (chartAt X.model x x) = 0

section Point

variable (x : X.carrier)

local notation "z₀" => chartAt X.model x x
local notation "s₀" => f x

private theorem center_target : (z₀) ∈ (chartAt X.model x).target :=
  (chartAt X.model x).map_source (mem_chart_source _ _)

private theorem center_source :
    f ((chartAt X.model x).symm (z₀)) ∈ (chartAt S.model (s₀)).source := by
  rw [(chartAt X.model x).left_inv (mem_chart_source _ _)]
  exact mem_chart_source _ _

private theorem center_input (v : HiggsMorphisms.Field S)
    (hv : MDifferentiableAt J(S) J(S).tangent
      (fun s => (⟨s,v s⟩ : TangentBundle J(S) S.carrier)) (s₀)) :
    DifferentiableAt ℂ (inChart S (s₀) v) (projected X S f x (s₀) (z₀)) := by
  rw [projected,(chartAt X.model x).left_inv (mem_chart_source _ _)]
  exact (mdifferentiableAt_iff S v _ _ (mem_chart_source _ _)).mp hv

/-- A single centered holomorphicity test suffices at a given point. -/
theorem mdifferentiableAt_contract (hhol : CenteredHolomorphic X S f θ)
    (v : HiggsMorphisms.Field S) (hv : MDifferentiableAt J(S) J(S).tangent
      (fun s => (⟨s,v s⟩ : TangentBundle J(S) S.carrier)) (s₀)) :
    MDifferentiableAt J(X) J(X).tangent
      (fun y => (⟨y,contract X S f θ v y⟩ : TangentBundle J(X) X.carrier)) x := by
  have hz := center_target X x
  have hs := center_source X S f x
  apply (mdifferentiableAt_iff X _ x x (mem_chart_source _ _)).mpr
  exact (VaryingContractions.differentiableAt (Φ := coeff X S f θ x (s₀))
    (differentiableAt_projected X S f x (s₀) (z₀) hz hs) (hhol x)
    (center_input X S f x v hv)).congr_of_eventuallyEq
      (inChart_contract X S f θ x (s₀) (z₀) hz hs v)

/-- The bracket of contractions vanishes at the point. Verticality
eliminates both derivatives of the moving base coefficients. -/
theorem bracket_contract
    (hvert : ∀ y b, mfderiv J(X) J(S) f y (θ y b) = 0)
    (hhol : CenteredHolomorphic X S f θ) (hcomm : CenteredCommute X S f θ)
    (v w : HiggsMorphisms.Field S)
    (hv : MDifferentiableAt J(S) J(S).tangent
      (fun s => (⟨s,v s⟩ : TangentBundle J(S) S.carrier)) (s₀))
    (hw : MDifferentiableAt J(S) J(S).tangent
      (fun s => (⟨s,w s⟩ : TangentBundle J(S) S.carrier)) (s₀)) :
    mlieBracket J(X) (contract X S f θ v) (contract X S f θ w) x = 0 := by
  have hz := center_target X x
  have hs := center_source X S f x
  have hx := mem_chart_source X.model x
  apply (mdifferentiable_chart (I := J(X)) x).mfderiv_injective hx
  rw [map_zero]
  refine (bracket_inChart X _ _ x x hx (mdifferentiableAt_contract X S f θ x hhol v hv)
    (mdifferentiableAt_contract X S f θ x hhol w hw)).trans ?_
  have he := inChart_contract X S f θ x (s₀) (z₀) hz hs
  rw [(he v).lieBracket_vectorField_eq (he w)]
  exact VaryingContractions.lieBracket_zero (Φ := coeff X S f θ x (s₀))
    (differentiableAt_projected X S f x (s₀) (z₀) hz hs) (hhol x)
    (projected_vertical X S f θ x (s₀) (z₀) hz hs hvert) (hcomm x)
    (center_input X S f x v hv) (center_input X S f x w hw)

end Point

private def coordinateField (s : S.carrier) (b : S.model) : HiggsMorphisms.Field S :=
  fun t => mfderiv J(S) J(S) (chartAt S.model s).symm (chartAt S.model s t) b

private theorem coordinateField_mdifferentiableAt (s t : S.carrier)
    (ht : t ∈ (chartAt S.model s).source) (b : S.model) :
    MDifferentiableAt J(S) J(S).tangent
      (fun y => (⟨y,coordinateField S s b y⟩ : TangentBundle J(S) S.carrier)) t := by
  let d := chartAt S.model s
  apply (mdifferentiableAt_iff S _ s t ht).mpr
  apply (differentiableAt_const b).congr_of_eventuallyEq
  filter_upwards [d.open_target.mem_nhds (d.map_source ht)] with z hz
  exact ((mdifferentiable_chart (I := J(S)) s).mfderiv (d.map_target hz)).apply_symm_apply b

/-- Recover the full coordinate holomorphicity condition. -/
theorem CenteredHolomorphic.holomorphic (hhol : CenteredHolomorphic X S f θ) :
    Holomorphic X S f θ := by
  intro p s z hz hs b
  exact (mdifferentiableAt_symm_iff X (contract X S f θ (coordinateField S s b)) p z hz).mp
    (mdifferentiableAt_contract X S f θ _ hhol _ (coordinateField_mdifferentiableAt S s _ hs b))

/-- Recover commutation in arbitrary charts from its centered test. -/
theorem CenteredCommute.commute
    (hvert : ∀ x b, mfderiv J(X) J(S) f x (θ x b) = 0)
    (hhol : CenteredHolomorphic X S f θ) (hcomm : CenteredCommute X S f θ) :
    Commute X S f θ := by
  intro p s z hz hs a b
  let x := (chartAt X.model p).symm z
  let v := coordinateField S s a
  let w := coordinateField S s b
  have hv := coordinateField_mdifferentiableAt S s (f x) hs a
  have hw := coordinateField_mdifferentiableAt S s (f x) hs b
  refine (bracket_inChart_symm X (contract X S f θ v) (contract X S f θ w) p z hz
    (mdifferentiableAt_contract X S f θ x hhol v hv)
    (mdifferentiableAt_contract X S f θ x hhol w hw)).symm.trans ?_
  unfold inChart
  rw [bracket_contract X S f θ x hvert hhol hcomm v w hv hw,map_zero]
  rfl

/-- The same Higgs object, verified solely in centered charts. -/
def centeredObject (hsurj : Function.Surjective f)
    (hsub : ∀ x, Function.Surjective (mfderiv J(X) J(S) f x))
    (hvert : ∀ x b, mfderiv J(X) J(S) f x (θ x b) = 0)
    (hhol : CenteredHolomorphic X S f θ) (hcomm : CenteredCommute X S f θ) :
    HiggsMorphisms.Object S :=
  object X S f θ hsurj hsub hvert
    (CenteredHolomorphic.holomorphic X S f θ hhol)
    (CenteredCommute.commute X S f θ hvert hhol hcomm)

end NonlinearBKNMorphism.VerticalContractions
