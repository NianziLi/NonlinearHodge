import NonlinearBKNMorphism.Geometry.Linearization.JetSplitting

/-!
# Holomorphic jet sequence and a smooth connection splitting

Use the same fiber charts for the tangent and endomorphism bundles.
In these frames the projection and the inclusion are constant linear
maps. A connection with smooth symbols induces a smooth retraction.
-/

noncomputable section

open Filter TopologicalSpace
open scoped Manifold ContDiff Topology
open NzLean.DifferentialGeometry.Bundle214 NzLean.ComplexGeometry.Definition21
open NzLean.DifferentialGeometry.Definition216
open ComplexFiberBundle.Geometry.ComplexBundles
open ComplexFiberBundle.Geometry.ComplexBundles.FrameAlgebra
open ComplexFiberBundle.Geometry.ComplexBundles.QuotientCoordinates
open ComplexFiberBundle.Geometry.DolbeaultOperators
open NzLean.DifferentialGeometry.Lemma232
open NonlinearBKNMorphism.Sections

namespace NonlinearBKNMorphism.Linearization.Curved.VerticalJet

set_option maxHeartbeats 900000

universe u v w z
variable {B V W : Type u} {X : Type v} {S : Type w} {Y : Type z}
  [NormedAddCommGroup B] [NormedSpace ℂ B] [FiniteDimensional ℂ B]
  [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℂ W]
  [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace (B × V) X] [IsManifold 𝓘(ℝ, B × V) ∞ X]
  [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  [ChartedSpace B S] [IsManifold 𝓘(ℂ, B) 1 S]
  [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y]
  [ChartedSpace V Y] [IsManifold 𝓘(ℝ, V) ∞ Y]
  {P : ComplexFiberBundleOver B V X S Y}
  {u : SmoothSection B V P.f} {θ : AlmostHiggsField P}
  {D : QuotientDbar P} {x : X} {s : S}

local notation "IX" => 𝓘(ℝ,B × V)
local notation "IB" => 𝓘(ℝ,B)
local notation "IC" => 𝓘(ℂ,B)

local notation "J" => V × (V →L[ℂ] V)
local notation "End" => Module.End ℂ

open Subfibrations
open private columns derivatives from NonlinearBKNMorphism.Geometry.Linearization.VerticalJetBundle

local instance jetSeqDim : FiniteDimensional ℂ V :=
  Module.Finite.of_restrictScalars_finite ℝ ℂ V
attribute [local instance] sliceAtlas fiber_manifold

local notation "F" => {x : X // P.f x = s}
local notation "IV" => 𝓘(ℂ,V)
local notation "A" => FiberSlice.adapted P s
local notation "E" => FiberSlice.chart P s

variable (N : FiberConnection P) (i j : {x : X // P.f x = s}) {y : {x : X // P.f x = s}}

/-- Tangent frames in the actual (1,0) relative tangent spaces. -/
def tangentFrames (P : ComplexFiberBundleOver B V X S Y) (s : S) :
    ComplexFrames V (fun x : {x : X // P.f x = s} => P.T10 x.val) V where
  source i := (FiberSlice.chart P s i).source
  isOpen i := (FiberSlice.chart P s i).open_source
  mem i := FiberSlice.mem P s i
  frame i _ hi := (FiberSlice.adapted P s i).frame hi
  change i j x := first (FiberSlice.adapted P s i) (FiberSlice.adapted P s j) x.val
  reads i j _ hi hj a := ((FiberSlice.adapted P s i).frame_change (FiberSlice.adapted P s j) hi hj a).symm
  regular i j _ hi hj := (derivatives i j hi hj).1

def endFrame (C : ProductChart P V) (hx : x ∈ C.c.source) :
    End (P.T10 x) ≃ₗ[ℂ] (V →L[ℂ] V) :=
  let e := C.frame hx
  { toFun := fun L => (e.toLinearMap.comp (L.comp e.symm.toLinearMap)).toContinuousLinearMap
    invFun := fun T => e.symm.toLinearMap.comp (T.toLinearMap.comp e.toLinearMap)
    map_add' := by
      intro L M
      apply ContinuousLinearMap.ext
      intro a
      exact map_add e (L (e.symm a)) (M (e.symm a))
    map_smul' := by
      intro r L
      apply ContinuousLinearMap.ext
      intro a
      exact map_smul e r (L (e.symm a))
    left_inv := by
      intro L
      apply LinearMap.ext
      intro a
      change e.symm (e (L (e.symm (e a)))) = _
      rw [e.symm_apply_apply,e.symm_apply_apply]
    right_inv := by
      intro T
      apply ContinuousLinearMap.ext
      intro a
      change e (e.symm (T (e (e.symm a)))) = _
      rw [e.apply_symm_apply,e.apply_symm_apply] }

def endChange (i j y : {x : X // P.f x = s}) : (V →L[ℂ] V) →L[ℂ] (V →L[ℂ] V) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun T => (first (A i) (A j) y.val).comp (T.comp (first (A j) (A i) y.val))
      map_add' := by intro a b; ext; simp
      map_smul' := by intro r a; ext; simp }

theorem end_change (hi : y ∈ (E i).source) (hj : y ∈ (E j).source)
    (L : End (P.T10 y.val)) :
    endChange i j y (endFrame (A i) hi L) = endFrame (A j) hj L := by
  apply ContinuousLinearMap.ext
  intro a
  let v := ((A j).frame hj).symm a
  have h : first (A j) (A i) y.val a = (A i).frame hi v := by
    rw [(A j).frame_change (A i) hj hi]
    unfold v
    rw [LinearEquiv.apply_symm_apply]
    rfl
  change first (A i) (A j) y.val ((A i).frame hi
    (L (((A i).frame hi).symm (first (A j) (A i) y.val a)))) = (A j).frame hj (L v)
  rw [h,LinearEquiv.symm_apply_apply]
  exact ((A i).frame_change (A j) hi hj _).symm

theorem end_regular (hi : y ∈ (E i).source) (hj : y ∈ (E j).source) :
    ContMDiffAt IV 𝓘(ℂ,(V →L[ℂ] V) →L[ℂ] (V →L[ℂ] V)) ∞ (endChange i j) y := by
  apply columns
  intro L
  apply columns
  intro b
  have d := (derivatives j i hj hi).1.clm_apply (contMDiffAt_const (c := b))
  exact (derivatives i j hi hj).1.clm_apply (L.contDiff.contDiffAt.comp_contMDiffAt d)

def endFrames (P : ComplexFiberBundleOver B V X S Y) (s : S) :
    ComplexFrames V (fun x : {x : X // P.f x = s} => End (P.T10 x.val)) (V →L[ℂ] V) where
  source i := (FiberSlice.chart P s i).source
  isOpen i := (FiberSlice.chart P s i).open_source
  mem i := FiberSlice.mem P s i
  frame i _ hi := endFrame (FiberSlice.adapted P s i) hi
  change := endChange
  reads i j _ hi hj := end_change i j hi hj
  regular i j _ hi hj := end_regular i j hi hj

/-- The injection and projection have their fixed linear models
in every common local trivialization of the three bundles. -/
theorem local_exact (hi : y ∈ (E i).source) :
    (∀ L : End (P.T10 y.val),
      frame N (A i) hi (includeEnd P y.val L) = (0,endFrame (A i) hi L)) ∧
    (∀ z : Fiber P y.val,
      (A i).frame hi (project P y.val z) = (frame N (A i) hi z).1) := by
  refine ⟨?_,fun _ => rfl⟩
  intro L
  change ((A i).frame hi 0,endFrame (A i) hi L -
    (N.symbol (A i) ((A i).c y.val)).flip ((A i).frame hi 0)) = _
  rw [map_zero,map_zero,sub_zero]

theorem holomorphic_exact (s : S) :
    ContMDiffVectorBundle ∞ (V →L[ℂ] V) (endFrames P s).core.Fiber IV ∧
    ContMDiffVectorBundle ∞ J (frames N s).core.Fiber IV ∧
    ContMDiffVectorBundle ∞ V (tangentFrames P s).core.Fiber IV ∧
    ∀ y : {x : X // P.f x = s}, Function.Injective (includeEnd P y.val) ∧
      LinearMap.range (includeEnd P y.val) = LinearMap.ker (project P y.val) ∧
      Function.Surjective (project P y.val) :=
  ⟨(endFrames P s).holomorphic_bundle,(frames N s).holomorphic_bundle,
    (tangentFrames P s).holomorphic_bundle,fun y =>
      let h := exact_sequence P y.val
      ⟨h.1,h.2.1,h.2.2.1⟩⟩

theorem split_frame (C : ProductChart P V) (hx : x ∈ C.c.source) (z : Fiber P x) :
    endFrame C hx (split P x z) =
      (frame N C hx z).2 + (N.symbol C (C.c x)).flip (frame N C hx z).1 := by
  change endFrame C hx z.2 =
    (endFrame C hx z.2 - (N.symbol C (C.c x)).flip (C.frame hx z.1)) +
    (N.symbol C (C.c x)).flip (C.frame hx z.1)
  rw [sub_add_cancel]

/-- The frame expression of the smooth retraction. -/
def splittingModel (C : ProductChart P V) (t : B) (p : V × J) : V →L[ℂ] V :=
  p.2.2 + (N.symbol C (t,p.1)).flip p.2.1

/-- Smoothness is only needed of the Christoffel symbols of the
given smooth connection. Holomorphicity of those symbols is unnecessary. -/
theorem splitting_smooth (C : ProductChart P V) {t : B} {p : V × J}
    (h : ContDiffAt ℝ ∞ (N.symbol C) (t,p.1)) :
    ContDiffAt ℝ ∞ (splittingModel N C t) p := by
  let L := (ContinuousLinearMap.flipₗᵢ ℂ V V V).toContinuousLinearEquiv.toContinuousLinearMap
  let R := ContinuousLinearMap.restrictScalarsL ℂ V (V →L[ℂ] V) ℝ ℝ
  have hd : ContDiffAt ℝ ∞ (fun q : V × J => N.symbol C (t,q.1)) p :=
    h.comp p (f := fun q : V × J => (t,q.1))
      (contDiffAt_const.prodMk contDiffAt_fst)
  have hk : ContDiff ℝ ∞ (fun M : V →L[ℂ] V →L[ℂ] V => (M.flip).restrictScalars ℝ) :=
    ContinuousLinearMap.contDiff (𝕜 := ℝ) («E» := V →L[ℂ] V →L[ℂ] V) («F» := V →L[ℝ] V →L[ℂ] V)
      (R.comp (L.restrictScalars ℝ))
  have he := hk.contDiffAt.comp p hd
  exact contDiffAt_snd.snd.add (he.clm_apply contDiffAt_snd.fst)

theorem splitting_at_jet (C : ProductChart P V) (hθ : RelativeField θ) (hx : x ∈ C.c.source)
    (a : B) :
    splittingModel N C (C.c x).1 ((C.c x).2,frame N C hx (ofHiggs N θ x a)) =
      endFrame C hx (N.linearized hθ x a) := (split_frame N C hx (ofHiggs N θ x a)).symm

/-- Translating the connection by a (1,0) tensor translates the
retraction by a map through the value projection. -/
def splitBy (K : FiberConnection.ChangeTensor P) (x : X) :
    Fiber P x →ₗ[ℂ] End (P.T10 x) :=
  split P x + (K x).flip.comp (project P x)

theorem splitBy_left (K : FiberConnection.ChangeTensor P) (x : X) :
    Function.LeftInverse (splitBy K x) (includeEnd P x) := by
  intro L
  change L + (K x).flip 0 = L
  rw [map_zero,add_zero]

theorem splitBy_jet (K : FiberConnection.ChangeTensor P) (hθ : RelativeField θ)
    (x : X) (a : B) :
    splitBy K x (ofHiggs N θ x a) = N.shiftedJet hθ K x a := rfl

theorem splitBy_identification (K : FiberConnection.ChangeTensor P)
    (hθ : RelativeField θ) (u : SmoothSection B V P.f) (s : S) (a : B)
    (hz : higgsRestriction P u θ s a = 0) :
    N.shiftedJet hθ K (u.map s) a = N.linearized hθ (u.map s) a :=
  section_independent N hθ u s a hz (splitBy_left K _)

end NonlinearBKNMorphism.Linearization.Curved.VerticalJet
