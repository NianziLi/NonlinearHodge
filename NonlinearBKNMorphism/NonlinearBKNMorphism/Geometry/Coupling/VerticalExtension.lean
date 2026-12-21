import NonlinearBKNMorphism.Geometry.Coupling.BundleRelative
import NonlinearBKNMorphism.Geometry.Coupling.SliceComoment

/-!
# Vertical extensions and the differential of the normalized moment
-/

noncomputable section
namespace NonlinearBKNMorphism.Coupling.Global

open NzLean.DifferentialGeometry.Bundle214
open Bochner MeasureTheory Set Filter Subfibrations
open scoped Manifold ContDiff Topology

universe u v w z r

variable {B V : Type u} {X : Type v} {S : Type w} {Z : Type z} {Y : Type r}
    [NormedAddCommGroup B] [NormedSpace ℝ B]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [TopologicalSpace X] [ChartedSpace (B × V) X]
    [TopologicalSpace S] [ChartedSpace B S]
    [TopologicalSpace Y] [ChartedSpace V Y] [IsManifold 𝓘(ℝ,V) ∞ Y]
    {f : X → S} {W : Subfibrations.TwoForm (B × V) X}
    {g : X → ℝ} {ξ : (x : X) → TangentSpace 𝓘(ℝ,B × V) x}
    {s : S}

open Sections Bochner.MetricTensor Bundle

local notation "E" => B × V
local notation "I" => 𝓘(ℝ,B × V)
local notation "TT" => TangentBundle 𝓘(ℝ,B × V) X

variable [IsManifold 𝓘(ℝ,B × V) ∞ X]
    (H : RealConnection B V f)

include H in
/-- Any single vertical vector can be extended near its point by
projecting a local smooth tangent vector field. -/
theorem extend_vertical (x : X) (v : E) (hv : D E B f x v = 0) :
    ∃ T : (y : X) → TangentSpace I y, T x = v ∧
      ContMDiffAt I ((I).prod I) ∞ (fun y => (⟨y,T y⟩ : TT)) x ∧
      ∀ᶠ y in 𝓝 x, D E B f y (T y) = 0 := by
  let c := chartAt E x
  have hx : x ∈ c.source := mem_chart_source _ _
  let u := D E E c x v
  let w : (y : X) → TangentSpace I y := fun y => D E E c.symm (c y) u
  let T : (y : X) → TangentSpace I y := fun y => w y - H.lift y (D E B f y (w y))
  have hf : ContMDiffOn I I ∞ c c.source := contMDiffOn_chart
  have hb : ContMDiffOn I I ∞ c.symm c.target := contMDiffOn_chart_symm
  have hw : w x = v := chartInverse_forward c hf hb x hx v
  refine ⟨T,?_,?_,?_⟩
  · change w x - H.lift x (D E B f x (w x)) = _
    erw [hw,hv,map_zero,sub_zero]
  · have ha := hf.contMDiffAt (c.open_source.mem_nhds hx)
    have hi := hb.contMDiffAt (c.open_target.mem_nhds (c.map_source hx))
    have hq : ContMDiffAt I ((I).prod I) ∞
        (fun y => (⟨c y,u⟩ : TangentBundle I E)) x := by
      refine contMDiffAt_totalSpace_iff.mpr ⟨ha,?_⟩
      simpa only [trivializationAt_model_space_apply] using!
        (contMDiffAt_const (c := u) : ContMDiffAt I I ∞ (fun _ => u) x)
    have hw' : ContMDiffAt I ((I).prod I) ∞ (fun y => (⟨y,w y⟩ : TT)) x := by
      apply ((hi.contMDiffAt_tangentMap (X := ⟨c x,u⟩) (m := ∞) (by simp)).comp x
        hq).congr_of_eventuallyEq
      filter_upwards [c.open_source.eventually_mem hx] with y hy
      exact congrArg (fun z => (⟨z,w y⟩ : TT)) (c.left_inv hy).symm
    exact (H.smooth _).comp x hw'
  · refine Eventually.of_forall fun y => ?_
    have he : D E B f y (H.lift y (D E B f y (w y))) = D E B f y (w y) := H.right _ _
    change D E B f y (w y - H.lift y (D E B f y (w y))) = 0
    erw [map_sub,he,sub_self]

namespace SymplecticSlice

variable [FiniteDimensional ℝ B] [FiniteDimensional ℝ V]

variable (F : SymplecticSlice V Y f s W)

include H in
theorem vertical_surjective (y : Y) (v : E) (hv : D E B f (F.incl y) v = 0) :
    ∃ z, D V E F.incl y z = v := by
  let i := (D V E F.incl y).toLinearMap
  let p := (D E B f (F.incl y)).toLinearMap
  have h : LinearMap.range i = LinearMap.ker p := by
    apply Submodule.eq_of_le_of_finrank_le
    · rintro _ ⟨z,rfl⟩
      exact F.vertical H.smoothProjection y z
    have hp : Function.Surjective p := fun b => ⟨_,H.right _ b⟩
    have he := p.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr hp,finrank_top, Module.finrank_prod] at he
    rw [LinearMap.finrank_range_of_inj (f := i) (F.immersion y)]
    omega
  exact (show v ∈ LinearMap.range i from h.symm ▸ (show v ∈ LinearMap.ker p from hv))

variable [MeasurableSpace V] [BorelSpace V] [MeasurableSpace Y] [BorelSpace Y]
    [SecondCountableTopology Y]

include H in
theorem differential_total
    (hn : IsNormalizedPrimitive F.measure (F.contraction (FiberComoment.along f ξ s)) (g ∘ F.incl))
    (x : X) (hx : f x = s) (hd : MDifferentiableAt I 𝓘(ℝ,ℝ) g x)
    (v : E) (hv : D E B f x v = 0) :
    D E ℝ g x v = -val W x ![ξ x,v] := by
  obtain ⟨y,hy⟩ := F.e.surjective ⟨x,hx⟩
  have he : F.incl y = x := congrArg Subtype.val hy
  subst x
  obtain ⟨z,rfl⟩ := F.vertical_surjective H y v hv
  have h := mfderiv_comp y hd
    (show MDifferentiableAt 𝓘(ℝ,V) I F.incl y from (F.smooth _).mdifferentiableAt (by simp))
  rw [hn.differential] at h
  exact (DFunLike.congr_fun h z).symm.trans (F.contraction_eval _ _ _)

variable [CompactSpace Y] [ConnectedSpace Y] (Z : ∀ t, SymplecticSlice V Y f t W)

omit [FiniteDimensional ℝ B] in
theorem admissible_normalized {r : S} (h : (comoment Z).Admissible ξ r)
    (hs : s ∈ (chartAt B r).source) :
    IsNormalizedPrimitive (Z s).measure ((Z s).contraction (FiberComoment.along f ξ s))
      ((comoment Z).value ξ ∘ (Z s).incl) := by
  let y := Classical.choice (inferInstance : Nonempty Y)
  have ha := (h ((Z s).incl y) (by rw [(Z s).projects]; exact hs)).2
  rw [(Z s).projects] at ha
  exact value_normalized Z ξ ha

omit [FiniteDimensional ℝ B] [IsManifold 𝓘(ℝ,B × V) ∞ X] in
theorem value_of_normalized (hf : ContMDiff I 𝓘(ℝ,B) ∞ f)
    (hd : ∀ x, f x = s → MDifferentiableAt I 𝓘(ℝ,ℝ) g x)
    (hv : ∀ x, f x = s → D E B f x (ξ x) = 0)
    (he : ∀ x, f x = s → ∀ v : E, D E B f x v = 0 →
      D E ℝ g x v = -val W x ![ξ x,v])
    (hz : (∫ y, g ((Z s).incl y) ∂(Z s).measure) = 0) :
    FiberComoment.along f ξ s ∈ (comoment Z).space s ∧
      ∀ x, f x = s → (comoment Z).value ξ x = g x := by
  let A := Z s
  have := A.finite
  have := A.measure_ne
  have hmd : MDifferentiable 𝓘(ℝ,V) 𝓘(ℝ,ℝ) (g ∘ A.incl) :=
    fun y => (hd _ (A.projects y)).comp y
      (show MDifferentiableAt 𝓘(ℝ,V) I A.incl y from (A.smooth _).mdifferentiableAt (by simp))
  have hn : IsNormalizedPrimitive A.measure (A.contraction (FiberComoment.along f ξ s))
      (g ∘ A.incl) := by
    refine ⟨hmd,?_,hmd.continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _),hz⟩
    intro y
    rw [mfderiv_comp y (hd _ (A.projects y))
      (show MDifferentiableAt 𝓘(ℝ,V) I A.incl y from (A.smooth _).mdifferentiableAt (by simp))]
    ext v
    exact he _ (A.projects y) _ (A.vertical hf y v)
  have ha : FiberComoment.along f ξ s ∈ A.hamiltonians :=
    ⟨fun x => hv _ x.property,_,hn⟩
  refine ⟨ha,?_⟩
  intro x hx
  obtain ⟨y,hy⟩ := A.e.surjective ⟨x,hx⟩
  have hy' : A.incl y = x := congrArg Subtype.val hy
  rw [← hy']
  exact congrFun ((value_normalized Z ξ ha).unique hn) y

end SymplecticSlice
end NonlinearBKNMorphism.Coupling.Global

