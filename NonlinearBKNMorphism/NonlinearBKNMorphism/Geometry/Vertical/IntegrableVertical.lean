import NonlinearBKNMorphism.Geometry.Vertical.CanonicalChange
import NonlinearBKNMorphism.Geometry.Linearization.HiggsCoefficient
import NonlinearBKNMorphism.Geometry.Correspondence.IntegrableAtlas

/-!
# The natural Dolbeault derivative in integrable charts

The chart on X is produced by the bracket condition. Its vertical
frame is the ordinary holomorphic coordinate frame. Both on X and on
a holomorphic section the canonical operator is the componentwise
antiholomorphic derivative in this frame.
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

namespace NonlinearBKNMorphism.Vertical.Native
open Linearization Linearization.Curved

set_option maxHeartbeats 900000

universe u v w z
variable {B V W : Type u} {X : Type v} {S : Type w} {Y : Type z}
  [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedSpace ℂ B]
  [IsScalarTower ℝ ℂ B] [FiniteDimensional ℂ B]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedSpace ℂ W]
  [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace (B × V) X] [IsManifold 𝓘(ℝ, B × V) ∞ X]
  [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  [ChartedSpace B S] [IsManifold 𝓘(ℂ, B) 1 S]
  [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y]
  [ChartedSpace V Y] [IsManifold 𝓘(ℝ, V) ∞ Y]
  {P : ComplexFiberBundleOver B V X S Y}
  {u : SmoothSection B V P.f}


local notation "IX" => 𝓘(ℝ,B × V)
local notation "IB" => 𝓘(ℝ,B)
local notation "IC" => 𝓘(ℂ,B)
local notation "IW" => 𝓘(ℝ,B × W)

variable [NormedSpace ℂ V] [IsScalarTower ℝ ℂ V]


open NzLean.ComplexGeometry.AssociatedBundle
open NonlinearHodge.PaperGeometry.LocalDolbeault
open Complex Graphs Subfibrations

universe m n
variable {E : Type m} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {M : Type n} [TopologicalSpace M] [ChartedSpace E M]
    (A : AlmostConnection P) (D : QuotientDbar P)
    (f : M → X) (σ : ∀ s, P.T10 (f s)) {s : M}

local notation "IE" => 𝓘(ℝ,E)


open ComplexCoordinates

variable (C : BaseCover (dolbeaultJ P D)) (hC : C.toCover.Smooth)
local instance smoothBase : IsManifold 𝓘(ℝ,B) ∞ S := Graphs.realBaseSmooth B S

omit [IsScalarTower ℝ ℂ V] in
/-- In a holomorphic product chart the term involving the derivative
of the lifted antiholomorphic field vanishes on the whole chart. -/
theorem canonical_holomorphic (i : X) (h : f s ∈ (C.atPoint i).e.source)
    (b q : E) :
    canonical (C.product hC i) D f σ s b q =
      splitC (V := V) false (mfderiv IE 𝓘(ℝ,V) (components (C.product hC i) f σ) s b)
        (mfderiv IE 𝓘(ℝ,V) (components (C.product hC i) f σ) s q) := by
  let R := C.product hC i
  have hs : f s ∈ R.c.source := h
  have he : ImmersedFamily.fixedLift D R (f s) (projected (B := B) (P := P) f s b) =ᶠ[𝓝 (R.g (f s))]
      fun _ => 0 := by
    have hd : ContinuousAt (fun z => ((R.c (f s)).1,z)) (R.g (f s)) :=
      continuousAt_const.prodMk continuousAt_id
    let d : B →L[ℂ] B := mfderiv IC IC R.d (P.f (f s))
    have hh : baseD R.d.symm (R.c (f s)).1
        (d (projected (B := B) (P := P) f s b)) = projected (B := B) (P := P) f s b := by
      rw [(R.over _ hs).2]
      exact R.base_left (R.over _ hs).1 _
    filter_upwards [hd.eventually (R.c.open_target.mem_nhds (R.c.map_source hs))] with z hz
    have ht := C.canonical hC i hz (d (projected (B := B) (P := P) f s b))
    change dbarCoefficient P D R.d.symm R.g R.c.symm _ ((R.c (f s)).1,z) = 0 at ht
    exact (congrArg (fun a => ImmersedFamily.fixedLift D R (f s) a z) hh.symm).trans ht
  unfold canonical
  rw [delta_congr he,delta_const,sub_zero]

namespace FiberConnection
variable (L : FiberConnection P V)

/-- In any holomorphic product chart the actual induced connection
has the ordinary componentwise (0,1) derivative. -/
theorem anti_holomorphic (hL : L.FiberDolbeault) (i : X)
    (h : f s ∈ (C.atPoint i).e.source)
    (hf : MDifferentiableAt IE IX f s)
    (hσ : MDifferentiableAt IE 𝓘(ℝ,V) (components (C.product hC i) f σ) s)
    {b q : E} (hq : mfderiv IE IX f s q = (dolbeaultJ P D).J (f s) (mfderiv IE IX f s b)) :
    (C.product hC i).frame h (L.anti A D f σ s b q) =
      splitC (V := V) false (mfderiv IE 𝓘(ℝ,V) (components (C.product hC i) f σ) s b)
        (mfderiv IE 𝓘(ℝ,V) (components (C.product hC i) f σ) s q) := by
  rw [L.anti_any_frame (C.product hC i) A D f σ hL h hf hσ hq]
  exact canonical_holomorphic D f σ C hC i h b q

/-- The same atlas simultaneously identifies the operator on X
and its pullback by *every* holomorphic section. -/
theorem integrable_anti (hL : L.FiberDolbeault)
    (hD : BracketClosed B V (antiPlane P D)) :
    ∃ C : BaseCover (dolbeaultJ P D), ∃ hC : C.toCover.Smooth,
      (∀ i x (hx : x ∈ (C.atPoint i).e.source) (τ : ∀ x, P.T10 x),
        MDifferentiableAt IX 𝓘(ℝ,V) (components (C.product hC i) id τ) x →
        ∀ v : B × V, (C.product hC i).frame hx
          (L.anti (E := B × V) A D id τ x v ((dolbeaultJ P D).J x v)) =
          splitC (V := V) false
            (mfderiv IX 𝓘(ℝ,V) (components (C.product hC i) id τ) x v)
            (mfderiv IX 𝓘(ℝ,V) (components (C.product hC i) id τ) x ((dolbeaultJ P D).J x v))) ∧
      ∀ u : SmoothSection B V P.f, (∀ s, dbar P u D s = 0) →
        ∀ i s (hs : u.map s ∈ (C.atPoint i).e.source) (τ : ∀ r, P.T10 (u.map r)),
        MDifferentiableAt IB 𝓘(ℝ,V) (components (C.product hC i) u.map τ) s →
        ∀ v : B, (C.product hC i).frame hs (L.anti A D u.map τ s v (I • v)) =
          splitC (V := V) false (mfderiv IB 𝓘(ℝ,V) (components (C.product hC i) u.map τ) s v)
            (mfderiv IB 𝓘(ℝ,V) (components (C.product hC i) u.map τ) s (I • v)) := by
  obtain ⟨C,hC⟩ := DolbeaultModel.base_atlas P D hD
  refine ⟨C,hC,?_,?_⟩
  · intro i x hx τ hτ v
    apply L.anti_holomorphic A D id τ C hC hL i hx mdifferentiableAt_id hτ
    rw [mfderiv_id]
    rfl
  · intro u hu i s hs τ hτ v
    exact L.anti_holomorphic A D u.map τ C hC hL i hs
      ((u.smooth s).mdifferentiableAt (by simp)) hτ
      ((dbar_zero_iff_commutes P u D).mp hu s v)

end FiberConnection

end NonlinearBKNMorphism.Vertical.Native
