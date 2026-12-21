import NonlinearBKNMorphism.Geometry.Subfibrations.PureConnection
import NonlinearBKNMorphism.Geometry.Subfibrations.ComplexSubmersionChart

/-!
# Pure lifts without compactness

A locally finite partition, subordinate to arbitrary submersion
coordinates, suffices to construct the pure lift. The base is
allowed to have no finite cover by coordinate charts.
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

local instance pureLocalSource : IsManifold 𝓘(ℝ,B × W) ∞ T := Graphs.realBaseSmooth (B × W) T
local instance pureLocalBase : IsManifold 𝓘(ℝ,B) ∞ S := Graphs.realBaseSmooth B S
local instance pureLocalBaseRank : FiniteDimensional ℝ B := Module.Finite.trans (R := ℝ) ℂ B
local instance pureLocalFiberRank : FiniteDimensional ℝ W := Module.Finite.trans (R := ℝ) ℂ W

namespace PureCover
open PureConstruction

open Bundle Set Filter
open scoped Topology

variable {F : ImmersedFamily I (B × W) T}

local notation "E₀" => B × W
local notation "IT" => 𝓘(ℝ,B × W)
local notation "TT" => TangentBundle 𝓘(ℝ,B × W) T
local notation "ITT" => (ModelWithCorners.prod IT IT)
local notation "π₀" => P.f ∘ F.u

open private smooth_coordinates smooth_complexPart
  from NonlinearBKNMorphism.Geometry.Subfibrations.PureConnection

variable (c : T → OpenPartialHomeomorph T (B × W))
    (cf : ∀ i, ContMDiffOn 𝓘(ℝ,B × W) 𝓘(ℝ,B × W) ∞ (c i) (c i).source)
    (ci : ∀ i, ContMDiffOn 𝓘(ℝ,B × W) 𝓘(ℝ,B × W) ∞ (c i).symm (c i).target)
    (ρ : SmoothPartitionOfUnity T 𝓘(ℝ,B × W) T univ)
    (sub : ρ.IsSubordinate fun i => (c i).source)
    (maps : ∀ i x, x ∈ (c i).source →
      (P.f ∘ F.u) x ∈ (chartAt B ((P.f ∘ F.u) i)).source)
    (pr : ∀ i x, x ∈ (c i).source →
      (c i x).1 = chartAt B ((P.f ∘ F.u) i) ((P.f ∘ F.u) x))

def average (x : T) : E₀ →ₗ[ℂ] E₀ :=
  ∑ᶠ i, ρ i x • complexPart (chartProjection (c i) x)

include cf ci sub

private theorem smooth_average :
    ContMDiff ITT ITT ∞ (fun y : TT => (⟨y.1,average c ρ y.1 y.2⟩ : TT)) := by
  intro p
  rw [smooth_coordinates]
  let R := fun y : TT => D E₀ E₀ (chartAt E₀ p.1) y.1
  let L := fun i (x : T) => complexPart (chartProjection (c i) x)
  have hp : ContMDiffAt ITT IT ∞ (fun y : TT => y.1) p :=
    contMDiffAt_proj (TangentSpace IT)
  have h : ContMDiffAt ITT IT ∞ (fun y : TT => ∑ i ∈ ρ.fintsupport p.1,
      ρ i y.1 • R y (L i y.1 y.2)) p := by
    apply ContMDiffAt.sum
    intro i hi
    exact (((ρ i).contMDiff p.1).comp p hp).smul (smooth_coordinates.mp
      (smooth_complexPart (p := p) (c i) (cf i) (ci i)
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


include maps pr

omit ci sub [IsScalarTower ℝ ℂ W] [FiniteDimensional ℂ W] [IsManifold 𝓘(ℂ,B × W) 1 T] in
private theorem projection (i x : T) (hx : x ∈ (c i).source) (u : E₀) :
    (D E₀ E₀ (c i) x u).1 = D B B (chartAt B ((π₀) i)) ((π₀) x) (F.π x u) := by
  let fst₀ := ContinuousLinearMap.fst ℝ B W
  have eq : fst₀ ∘ (c i) =ᶠ[𝓝 x] chartAt B ((π₀) i) ∘ (π₀) :=
    ((c i).open_source.eventually_mem hx).mono (pr i)
  have he := eq.mfderiv_eq (I := IT) (I' := 𝓘(ℝ,B))
  have hd := ((cf i).contMDiffAt ((c i).open_source.mem_nhds hx)).mdifferentiableAt (by simp)
  have he' : ContMDiffOn 𝓘(ℝ,B) 𝓘(ℝ,B) ∞
      (chartAt B ((π₀) i)) (chartAt B ((π₀) i)).source := contMDiffOn_chart
  have hq := (he'.contMDiffAt ((chartAt B ((π₀) i)).open_source.mem_nhds
    (maps i x hx))).mdifferentiableAt (by simp)
  rw [mfderiv_comp _ fst₀.differentiableAt.mdifferentiableAt hd,
    mfderiv_eq_fderiv, fst₀.fderiv,
    mfderiv_comp _ hq (F.projection_diff x)] at he
  rw [F.projection]
  exact DFunLike.congr_fun he u

omit [FiniteDimensional ℂ W] [IsManifold 𝓘(ℂ,B × W) 1 T] in
private theorem local_vertical (i x : T) (hi : i ∈ ρ.finsupport x) (v : E₀) :
    F.π x (complexPart (chartProjection (c i) x) v) = 0 := by
  have hx : x ∈ (c i).source := sub i
    ((ρ.mem_fintsupport_iff _ _).mp (ρ.finsupport_subset_fintsupport x hi))
  have hz (w : E₀) : F.π x (chartProjection (c i) x w) = 0 := by
    have h := projection c cf maps pr i x hx (chartProjection (c i) x w)
    have hj := forward_chartInverse (c i) (cf i) (ci i) x hx (0,(D E₀ E₀ (c i) x w).2)
    have hp : D E₀ E₀ (c i) x (chartProjection (c i) x w) =
        (0,(D E₀ E₀ (c i) x w).2) := hj
    rw [hp] at h
    have ha := chartInverse_forward (chartAt B ((π₀) i)) contMDiffOn_chart contMDiffOn_chart_symm
      ((π₀) x) (maps i x hx) (F.π x (chartProjection (c i) x w))
    exact ha.symm.trans ((congrArg (chartInverse _ _) h.symm).trans (map_zero _))
  change (F.π x).restrictScalars ℝ ((2 : ℝ)⁻¹ • (chartProjection (c i) x v -
    Complex.I • chartProjection (c i) x (Complex.I • v))) = 0
  rw [map_smul,LinearMap.restrictScalars_apply,map_sub,map_smul,hz,hz,smul_zero,sub_self,smul_zero]

omit [FiniteDimensional ℂ W] [IsManifold 𝓘(ℂ,B × W) 1 T] in
private theorem local_fixed (i x : T) (hi : i ∈ ρ.finsupport x) (v : E₀)
    (hv : F.π x v = 0) : complexPart (chartProjection (c i) x) v = v := by
  have hx : x ∈ (c i).source := sub i
    ((ρ.mem_fintsupport_iff _ _).mp (ρ.finsupport_subset_fintsupport x hi))
  have he (w : E₀) (hw : F.π x w = 0) : chartProjection (c i) x w = w := by
    have h := projection c cf maps pr i x hx w
    rw [hw,map_zero] at h
    change D E₀ E₀ (c i).symm (c i x) (0,(D E₀ E₀ (c i) x w).2) = w
    rw [← h,Prod.mk.eta]
    exact chartInverse_forward (c i) (cf i) (ci i) x hx w
  change (2 : ℝ)⁻¹ • (chartProjection (c i) x v -
    Complex.I • chartProjection (c i) x (Complex.I • v)) = v
  rw [he v hv,he _ (by rw [map_smul,hv,smul_zero]),smul_smul,Complex.I_mul_I,neg_one_smul,
    sub_neg_eq_add,← two_smul ℝ,inv_smul_smul₀ (by norm_num : (2 : ℝ) ≠ 0)]

theorem exists_of_cover : Nonempty F.PureLift := by
  choose j hj using fun x => (F.π x).exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr (F.onto x))
  let R := average c ρ
  have hr (x : T) (v : E₀) :
      R x v = ∑ i ∈ ρ.finsupport x, ρ i x • complexPart (chartProjection (c i) x) v := by
    unfold R average
    rw [← ρ.sum_finsupport_smul_eq_finsum x (fun i y => complexPart (chartProjection (c i) y)),
      LinearMap.sum_apply]
    rfl
  have hv (x : T) (v : E₀) : F.π x (R x v) = 0 := by
    change (F.π x).restrictScalars ℝ (R x v) = 0
    rw [hr,map_sum]
    exact Finset.sum_eq_zero fun i hi => by
      rw [map_smul,LinearMap.restrictScalars_apply,local_vertical c cf ci ρ sub maps pr i x hi,smul_zero]
  have hf (x : T) (v : E₀) (h : F.π x v = 0) : R x v = v := by
    rw [hr]
    calc
      _ = ∑ i ∈ ρ.finsupport x, ρ i x • v :=
        Finset.sum_congr rfl fun i hi => congrArg (ρ i x • ·) (local_fixed c cf ci ρ sub maps pr i x hi v h)
      _ = v := by rw [← Finset.sum_smul,ρ.sum_finsupport x (mem_univ x),one_smul]
  have right (x : T) (b : B) : F.π x (j x b) = b := LinearMap.congr_fun (hj x) b
  refine ⟨fun x => j x - (R x).comp (j x),?_,?_⟩
  · intro x b
    rw [LinearMap.sub_apply,LinearMap.comp_apply,map_sub,right,hv,sub_zero]
  have he (x : T) (v : E₀) : v - (j x - (R x).comp (j x)) (F.π x v) = R x v := by
    have h := hf x (v - j x (F.π x v)) (by rw [map_sub,right,sub_self])
    rw [map_sub] at h
    rw [LinearMap.sub_apply,LinearMap.comp_apply,← sub_add,← h,sub_add_cancel]
  exact (smooth_average c cf ci ρ sub).congr fun y =>
    congrArg (fun v => (⟨y.1,v⟩ : TT)) (he y.1 y.2)


end PureCover

variable (F : ImmersedFamily I (B × W) T) [T2Space T] [SecondCountableTopology T]

/-- In particular every proper sub-fibration admits a pure lift,
even over a noncompact base. -/
theorem pureLift_nonempty : Nonempty F.PureLift := by
  have he (x : T) (v : B × W) :
      D (B × W) B (P.f ∘ F.u) x (Complex.I • v) =
        Complex.I • D (B × W) B (P.f ∘ F.u) x v := by
    exact (F.projection x _).symm.trans ((map_smul (F.π x) _ _).trans
      (congrArg (Complex.I • ·) (F.projection x v)))
  have ho (x : T) : Function.Surjective (D (B × W) B (P.f ∘ F.u) x) := by
    intro b
    obtain ⟨w,hw⟩ := F.onto x b
    exact ⟨w,(F.projection x w).symm.trans hw⟩
  choose c mem cf ci maps pr _ using
    complex_submersion_chart (P.smooth.comp F.smooth) he ho
  have : LocallyCompactSpace T := ChartedSpace.locallyCompactSpace (B × W) T
  obtain ⟨ρ,hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate 𝓘(ℝ,B × W)
    isClosed_univ (fun i => (c i).source) (fun i => (c i).open_source)
    (fun x _ => Set.mem_iUnion.mpr ⟨x,mem x⟩)
  exact PureCover.exists_of_cover c cf ci ρ hρ maps pr

end ImmersedFamily
end NonlinearBKNMorphism.Subfibrations

