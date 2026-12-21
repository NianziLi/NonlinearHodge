import NonlinearBKNMorphism.Geometry.Subfibrations.SplitMetric
import NonlinearBKNMorphism.Geometry.Correspondence.ImmersedExterior
import NonlinearBKNMorphism.Geometry.Correspondence.SmoothChartJ

/-!
# Existence of a pure connection on an immersed family

Projecting charts give real vertical retractions. Take their complex
linear parts and glue the resulting retractions with a partition of
unity. Their common restriction to the vertical bundle is the identity.
-/

noncomputable section
open scoped Manifold ContDiff
open NzLean.DifferentialGeometry.Bundle214 NzLean.ComplexGeometry.Definition21
namespace NonlinearBKNMorphism.Subfibrations
open Graphs Graphs.SmoothMorphism Transgression Coupling Bochner

universe u v w z d t

variable {B V : Type u} {X : Type v} {S : Type w} {Y : Type z}
    [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedSpace ℂ B]
    [IsScalarTower ℝ ℂ B] [FiniteDimensional ℂ B]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
    [ChartedSpace (B × V) X] [IsManifold 𝓘(ℝ,B × V) ∞ X]
    [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
    [ChartedSpace B S] [IsManifold 𝓘(ℂ,B) 1 S]
    [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y]
    [ChartedSpace V Y] [IsManifold 𝓘(ℝ,V) ∞ Y]
    {P : ComplexFiberBundleOver B V X S Y}
    {W : Type u} [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedSpace ℂ W]
    [IsScalarTower ℝ ℂ W] [FiniteDimensional ℂ W]
    {T : Type t} [TopologicalSpace T] [ChartedSpace (B × W) T] [IsManifold 𝓘(ℂ,B × W) 1 T]
    {I : TotalJ P}

namespace ImmersedFamily
open Coupling.Global Graphs.Hamiltonian Sections
open NzLean.DifferentialGeometry.Definition216
open ComplexFiberBundle.Geometry.ComplexBundles
open ComplexFiberBundle.Geometry.ComplexBundles.FrameAlgebra
open ComplexFiberBundle.Geometry.ComplexBundles.QuotientCoordinates
open ComplexFiberBundle.Geometry.DolbeaultOperators
open NzLean.RelativelyKahlerFibrations.Definition42

open Coupling.Global MeasureTheory MetricTensor

local instance pureConnectionSource : IsManifold 𝓘(ℝ,B × W) ∞ T := Graphs.realBaseSmooth (B × W) T
local instance pureConnectionBase : IsManifold 𝓘(ℝ,B) ∞ S := Graphs.realBaseSmooth B S
local instance pureConnectionBaseRank : FiniteDimensional ℝ B := Module.Finite.trans (R := ℝ) ℂ B
local instance pureConnectionFiberRank : FiniteDimensional ℝ W := Module.Finite.trans (R := ℝ) ℂ W

namespace PureConstruction

open Bundle Set Filter
open scoped Topology

variable {F : ImmersedFamily I (B × W) T}

local notation "E₀" => B × W
local notation "IT" => 𝓘(ℝ,B × W)
local notation "TT" => TangentBundle 𝓘(ℝ,B × W) T
local notation "ITT" => (ModelWithCorners.prod IT IT)
local notation "π₀" => P.f ∘ F.u

private theorem smooth_coordinates {p : TT} {v : TT → E₀} :
    ContMDiffAt ITT ITT ∞ (fun y : TT => (⟨y.1,v y⟩ : TT)) p ↔
      ContMDiffAt ITT IT ∞ (fun y : TT => D E₀ E₀ (chartAt E₀ p.1) y.1 (v y)) p := by
  have hp : ContMDiffAt ITT IT ∞ (fun y : TT => y.1) p :=
    contMDiffAt_proj (TangentSpace IT)
  rw [contMDiffAt_totalSpace_iff,and_iff_right hp]
  have he : (fun y : TT => (trivializationAt E₀ (TangentSpace IT) p.1
      (⟨y.1,v y⟩ : TT)).2) =ᶠ[𝓝 p]
      (fun y : TT => D E₀ E₀ (chartAt E₀ p.1) y.1 (v y)) := by
    filter_upwards [hp.continuousAt.preimage_mem_nhds
      ((chartAt E₀ p.1).open_source.mem_nhds (mem_chart_source _ _))] with y hy
    have hm : y.1 ∈ (trivializationAt E₀ (TangentSpace IT) p.1).baseSet := hy
    erw [← Trivialization.continuousLinearMapAt_apply_of_mem ℝ _ hm,
      TangentBundle.continuousLinearMapAt_trivializationAt hy]
    rfl
  exact he.contMDiffAt_iff

private theorem smooth_rotation {p : TT} {v : TT → E₀}
    (hv : ContMDiffAt ITT ITT ∞ (fun y : TT => (⟨y.1,v y⟩ : TT)) p) :
    ContMDiffAt ITT ITT ∞ (fun y : TT => (⟨y.1,Complex.I • v y⟩ : TT)) p := by
  have hp : ContMDiffAt ITT IT ∞ (fun y : TT => y.1) p :=
    contMDiffAt_proj (TangentSpace IT)
  rw [smooth_coordinates] at hv ⊢
  let L := Complex.I • (ContinuousLinearMap.id ℝ E₀)
  apply ((L.contDiff.contMDiff).contMDiffAt.comp p hv).congr_of_eventuallyEq
  filter_upwards [hp.continuousAt.preimage_mem_nhds
    ((chartAt E₀ p.1).open_source.mem_nhds (mem_chart_source _ _))] with y hy
  exact FiberBlocks.chartAt_deriv_I _ _ hy _

def chartProjection (c : OpenPartialHomeomorph T E₀) (x : T) : E₀ →ₗ[ℝ] E₀ :=
  (D E₀ E₀ c.symm (c x)).toLinearMap.comp ((LinearMap.inr ℝ B W).comp
    ((LinearMap.snd ℝ B W).comp (D E₀ E₀ c x).toLinearMap))

private theorem smooth_chartProjection {p : TT} (c : OpenPartialHomeomorph T E₀)
    (cf : ContMDiffOn IT IT ∞ c c.source) (ci : ContMDiffOn IT IT ∞ c.symm c.target)
    (hx : p.1 ∈ c.source) :
    ContMDiffAt ITT ITT ∞ (fun y : TT => (⟨y.1,chartProjection c y.1 y.2⟩ : TT)) p := by
  have hp : ContMDiffAt ITT IT ∞ (fun y : TT => y.1) p :=
    contMDiffAt_proj (TangentSpace IT)
  have hc := cf.contMDiffAt (c.open_source.mem_nhds hx)
  have hm := hc.contMDiffAt_tangentMap (X := p) (m := ∞) (by simp)
  have hv : ContMDiffAt ITT IT ∞ (fun y : TT => D E₀ E₀ c y.1 y.2) p := by
    simpa only [trivializationAt_model_space_apply] using! (contMDiffAt_totalSpace_iff.mp hm).2
  let q := fun y : TT => (⟨c y.1,(0,(D E₀ E₀ c y.1 y.2).2)⟩ : TangentBundle IT E₀)
  have hq : ContMDiffAt ITT ITT ∞ q p := by
    refine contMDiffAt_totalSpace_iff.mpr ⟨hc.comp p hp,?_⟩
    let L := (ContinuousLinearMap.inr ℝ B W).comp (ContinuousLinearMap.snd ℝ B W)
    simpa only [trivializationAt_model_space_apply] using!
      ((L.contDiff.contMDiff).contMDiffAt.comp p hv)
  have hi := (ci.contMDiffAt (c.open_target.mem_nhds (c.map_source hx))).contMDiffAt_tangentMap
    (X := q p) (m := ∞) (by simp)
  apply (hi.comp p hq).congr_of_eventuallyEq
  filter_upwards [hp.continuousAt.preimage_mem_nhds (c.open_source.mem_nhds hx)] with y hy
  change (⟨y.1,chartProjection c y.1 y.2⟩ : TT) =
    ⟨c.symm (c y.1),chartProjection c y.1 y.2⟩
  exact congrArg (fun x => (⟨x,chartProjection c y.1 y.2⟩ : TT)) (c.left_inv hy).symm

open private split_scalar from
  NonlinearBKNMorphism.Geometry.Correspondence.SubfibrationLifts

def complexPart (M : E₀ →ₗ[ℝ] E₀) : E₀ →ₗ[ℂ] E₀ :=
  let A := (2 : ℝ)⁻¹ • (M - Complex.I • M.comp (Complex.I • (LinearMap.id : E₀ →ₗ[ℝ] E₀)))
  have h (v : E₀) : A (Complex.I • v) = Complex.I • A v := by
    simp only [A,LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.comp_apply,
      LinearMap.id_apply, smul_smul, Complex.I_mul_I, neg_one_smul, map_neg, smul_neg]
    rw [smul_comm Complex.I, smul_sub Complex.I, smul_smul, Complex.I_mul_I, neg_one_smul]
    simp [add_comm]
  { toFun := A
    map_add' := map_add A
    map_smul' := by
      intro z v
      change A (z • v) = z • A v
      rw [split_scalar z v,split_scalar z (A v), map_add, map_smul, map_smul, h] }

private theorem smooth_complexPart {p : TT} (c : OpenPartialHomeomorph T E₀)
    (cf : ContMDiffOn IT IT ∞ c c.source) (ci : ContMDiffOn IT IT ∞ c.symm c.target)
    (hx : p.1 ∈ c.source) :
    ContMDiffAt ITT ITT ∞ (fun y : TT => (⟨y.1,complexPart (chartProjection c y.1) y.2⟩ : TT)) p := by
  let q := fun y : TT => (⟨y.1,Complex.I • (show E₀ from y.2)⟩ : TT)
  have hq : ContMDiffAt ITT ITT ∞ q p := smooth_rotation (v := fun y => y.2) contMDiffAt_id
  have ha := smooth_chartProjection (p := p) c cf ci hx
  have hb := smooth_rotation (v := fun y => chartProjection c y.1 (Complex.I • (show E₀ from y.2)))
    ((smooth_chartProjection (p := q p) c cf ci hx).comp p hq)
  rw [smooth_coordinates] at ha hb ⊢
  have hk : ContMDiffAt ITT 𝓘(ℝ) ∞ (fun _ => (2 : ℝ)⁻¹) p := contMDiffAt_const
  have h := hk.smul (ha.sub hb)
  apply h.congr_of_eventuallyEq
  filter_upwards with y
  change D E₀ E₀ (chartAt E₀ p.1) y.1
    ((2 : ℝ)⁻¹ • (chartProjection c y.1 y.2 - Complex.I •
      chartProjection c y.1 (Complex.I • (show E₀ from y.2)))) = _
  rw [map_smul,map_sub]
  rfl

variable [MeasurableSpace B] [MeasurableSpace S]
    {σ : Measure S} {τ : Measure B} {A : VolumeAtlas σ τ}
    (C : GraphVolume.Projecting W A (P.f ∘ F.u))
    (ρ : SmoothPartitionOfUnity T 𝓘(ℝ,B × W) T univ)
    (sub : ρ.IsSubordinate fun i => (C.c i).source)

def average (x : T) : E₀ →ₗ[ℂ] E₀ :=
  ∑ᶠ i, ρ i x • complexPart (chartProjection (C.c i) x)

include sub

private theorem smooth_average :
    ContMDiff ITT ITT ∞ (fun y : TT => (⟨y.1,average C ρ y.1 y.2⟩ : TT)) := by
  intro p
  rw [smooth_coordinates]
  let R := fun y : TT => D E₀ E₀ (chartAt E₀ p.1) y.1
  let L := fun i (x : T) => complexPart (chartProjection (C.c i) x)
  have hp : ContMDiffAt ITT IT ∞ (fun y : TT => y.1) p :=
    contMDiffAt_proj (TangentSpace IT)
  have h : ContMDiffAt ITT IT ∞ (fun y : TT => ∑ i ∈ ρ.fintsupport p.1,
      ρ i y.1 • R y (L i y.1 y.2)) p := by
    apply ContMDiffAt.sum
    intro i hi
    exact (((ρ i).contMDiff p.1).comp p hp).smul (smooth_coordinates.mp
      (smooth_complexPart (p := p) (C.c i) (C.forward i) (C.inverse i)
        (sub i ((ρ.mem_fintsupport_iff _ _).mp hi))))
  apply h.congr_of_eventuallyEq
  filter_upwards [hp.continuousAt.eventually (ρ.eventually_fintsupport_subset p.1)] with y hy
  erw [average,finsum_eq_sum_of_support_subset _ (s := ρ.fintsupport p.1), LinearMap.sum_apply,
    map_sum]
  · exact Finset.sum_congr rfl fun i _ => by
      exact map_smul (R y) (ρ i y.1) (L i y.1 y.2)
  intro i hi
  apply hy
  rw [ρ.mem_fintsupport_iff]
  apply subset_tsupport
  intro e
  apply hi
  change ρ i y.1 = 0 at e
  simp [e]

omit [FiniteDimensional ℂ W] [IsManifold 𝓘(ℂ, B × W) 1 T] in
private theorem local_vertical (i x : T) (hi : i ∈ ρ.finsupport x) (v : E₀) :
    F.π x (complexPart (chartProjection (C.c i) x) v) = 0 := by
  have hx : x ∈ (C.c i).source := sub i
    ((ρ.mem_fintsupport_iff _ _).mp (ρ.finsupport_subset_fintsupport x hi))
  have hz (w : E₀) : F.π x (chartProjection (C.c i) x w) = 0 := by
    rw [F.projection]
    exact (C.back_projection F.projection_diff i x hx (0,(D E₀ E₀ (C.c i) x w).2)).trans
      (map_zero _)
  change (F.π x).restrictScalars ℝ ((2 : ℝ)⁻¹ • (chartProjection (C.c i) x v -
    Complex.I • chartProjection (C.c i) x (Complex.I • v))) = 0
  rw [map_smul,LinearMap.restrictScalars_apply,map_sub,map_smul,hz,hz,smul_zero,sub_self,smul_zero]

omit [FiniteDimensional ℂ W] [IsManifold 𝓘(ℂ, B × W) 1 T] in
private theorem local_fixed (i x : T) (hi : i ∈ ρ.finsupport x) (v : E₀)
    (hv : F.π x v = 0) : complexPart (chartProjection (C.c i) x) v = v := by
  have hx : x ∈ (C.c i).source := sub i
    ((ρ.mem_fintsupport_iff _ _).mp (ρ.finsupport_subset_fintsupport x hi))
  have he (w : E₀) (hw : F.π x w = 0) : chartProjection (C.c i) x w = w := by
    have h := C.projection F.projection_diff i x hx w
    rw [← show F.π x w = D E₀ B (π₀) x w from F.projection x w,hw,map_zero] at h
    change D E₀ E₀ (C.c i).symm (C.c i x) (0,(D E₀ E₀ (C.c i) x w).2) = w
    rw [← h,Prod.mk.eta]
    exact C.reverse i x hx w
  change (2 : ℝ)⁻¹ • (chartProjection (C.c i) x v -
    Complex.I • chartProjection (C.c i) x (Complex.I • v)) = v
  rw [he v hv,he _ (by rw [map_smul,hv,smul_zero]),smul_smul,Complex.I_mul_I,neg_one_smul,
    sub_neg_eq_add,← two_smul ℝ,inv_smul_smul₀ (by norm_num : (2 : ℝ) ≠ 0)]

theorem exists_of_projecting : Nonempty F.PureLift := by
  choose j hj using fun x => (F.π x).exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr (F.onto x))
  let R := average C ρ
  have hr (x : T) (v : E₀) :
      R x v = ∑ i ∈ ρ.finsupport x, ρ i x • complexPart (chartProjection (C.c i) x) v := by
    unfold R average
    rw [← ρ.sum_finsupport_smul_eq_finsum x (fun i y => complexPart (chartProjection (C.c i) y)),
      LinearMap.sum_apply]
    rfl
  have hv (x : T) (v : E₀) : F.π x (R x v) = 0 := by
    change (F.π x).restrictScalars ℝ (R x v) = 0
    rw [hr,map_sum]
    exact Finset.sum_eq_zero fun i hi => by
      rw [map_smul,LinearMap.restrictScalars_apply,local_vertical C ρ sub i x hi,smul_zero]
  have hf (x : T) (v : E₀) (h : F.π x v = 0) : R x v = v := by
    rw [hr]
    calc
      _ = ∑ i ∈ ρ.finsupport x, ρ i x • v :=
        Finset.sum_congr rfl fun i hi => congrArg (ρ i x • ·) (local_fixed C ρ sub i x hi v h)
      _ = v := by rw [← Finset.sum_smul,ρ.sum_finsupport x (mem_univ x),one_smul]
  have right (x : T) (b : B) : F.π x (j x b) = b := LinearMap.congr_fun (hj x) b
  refine ⟨fun x => j x - (R x).comp (j x),?_,?_⟩
  · intro x b
    rw [LinearMap.sub_apply,LinearMap.comp_apply,map_sub,right,hv,sub_zero]
  have he (x : T) (v : E₀) : v - (j x - (R x).comp (j x)) (F.π x v) = R x v := by
    have h := hf x (v - j x (F.π x v)) (by rw [map_sub,right,sub_self])
    rw [map_sub] at h
    rw [LinearMap.sub_apply,LinearMap.comp_apply,← sub_add,← h,sub_add_cancel]
  exact (smooth_average C ρ sub).congr fun y =>
    congrArg (fun v => (⟨y.1,v⟩ : TT)) (he y.1 y.2)

end PureConstruction

variable (F : ImmersedFamily I (B × W) T) [MeasurableSpace B] [BorelSpace B]
    [MeasurableSpace S] [BorelSpace S] [T2Space T] [CompactSpace T]

/-- A compact immersed family admits a smooth pure connection. -/
theorem exists_pureLift {η : Subfibrations.TwoForm B S}
    (hη : Subfibrations.Hermitian (baseComplex B S) η) : Nonempty F.PureLift := by
  have : CompactSpace S := isCompact_univ_iff.mp
    ((Set.range_eq_univ.mpr F.surj) ▸ isCompact_range (P.smooth.comp F.smooth).continuous)
  let A := (baseMetric η hη).atlas (Module.finBasis ℝ B) (Module.finrank ℂ B)
  let C := F.projecting (A := A) (fun _ => contMDiffOn_chart)
  obtain ⟨ρ,hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate 𝓘(ℝ,B × W)
    isClosed_univ (fun i => (C.c i).source) (fun i => (C.c i).open_source)
    (fun x _ => Set.mem_iUnion.mpr ⟨x,C.mem x⟩)
  exact PureConstruction.exists_of_projecting C ρ hρ

end ImmersedFamily
end NonlinearBKNMorphism.Subfibrations
