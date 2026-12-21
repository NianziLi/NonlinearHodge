import NonlinearBKNMorphism.Geometry.Graphs.PreferredCover
import NonlinearBKNMorphism.Geometry.Subfibrations.FiberSubmanifold
import NonlinearBKNMorphism.Analysis.Vanishing.CompactFiberExact
import NonlinearBKNMorphism.Analysis.Vanishing.PotentialSection

/-!
# The compact fiber obstruction for the intrinsic level set

A smooth atlas realizing the total complex structure can be adapted
to the projection. Restrict its charts to a fiber, compute the actual
derivative of the inclusion in the original smooth structure and recover
the given vertical complex structure. This supplies the slice needed
for the exact-form obstruction.
-/

noncomputable section
namespace NonlinearBKNMorphism.Graphs

open Bochner Coupling.Global Sections ComplexCoordinates Subfibrations
open NzLean.DifferentialGeometry.Bundle214 NzLean.ComplexGeometry.Definition21
open ComplexFiberBundle.Geometry.ComplexBundles
open ComplexFiberBundle.Geometry.ComplexBundles.QuotientCoordinates
open NzLean.DifferentialGeometry.Definition216
open scoped Manifold ContDiff Topology

universe u v w z

variable {B V : Type u} {X : Type v} {S : Type w} {Y : Type z}
  [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedSpace ℂ B]
  [IsScalarTower ℝ ℂ B] [FiniteDimensional ℂ B]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedSpace ℂ V] [IsScalarTower ℝ ℂ V]
  [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace (B × V) X] [IsManifold 𝓘(ℝ, B × V) ∞ X]
  [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  [ChartedSpace B S] [IsManifold 𝓘(ℂ, B) 1 S]
  [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y]
  [ChartedSpace V Y] [IsManifold 𝓘(ℝ, V) ∞ Y]
  {P : ComplexFiberBundleOver B V X S Y} {J : TotalJ P}

local instance compactLevelBaseRank : FiniteDimensional ℝ B := Module.Finite.trans (R := ℝ) ℂ B
local instance compactLevelRank : FiniteDimensional ℂ V :=
  Module.Finite.of_restrictScalars_finite ℝ ℂ V

namespace BaseCover

variable (A : BaseCover J) (s : S)

local notation "E" => B × V
local notation "Level" => {x : X // P.f x = s}
local notation "incl" => (Subtype.val : Level → X)

private structure LevelData {T : Type*} [TopologicalSpace T]
    (f : T → S) (s : S) (e : T → OpenPartialHomeomorph T E) where
  charts : ChartedSpace V {x : T // f x = s}
  manifold : letI := charts
             IsManifold 𝓘(ℂ,V) 1 {x : T // f x = s}
  source : letI := charts
           ∀ x : {x : T // f x = s}, (chartAt V x).source = Subtype.val ⁻¹' (e x.val).source
  reads : letI := charts
          ∀ x y : {x : T // f x = s}, y ∈ (chartAt V x).source →
            e x.val y.val = (chartAt B s s, chartAt V x y)

private def dataOfProjection {T : Type*} [TopologicalSpace T]
    [ChartedSpace E T] [IsManifold 𝓘(ℂ,E) 1 T] (f : T → S) (s : S)
    (hp : ∀ x y, y ∈ (chartAt E x).source → f y ∈ (chartAt B (f x)).source ∧
      (chartAt E x y).1 = chartAt B (f x) (f y)) :
    LevelData f s (chartAt E) := by
  let _ := realBaseSmooth E T
  have hm (x : {x // f x = s}) (y : T) (hy : y ∈ (chartAt E x.val).source) :
      f y ∈ (chartAt B s).source ∧ (chartAt E x.val y).1 = chartAt B s (f y) := by
    have h := hp x.val y hy
    rwa [x.property] at h
  let C : FiberCoordinates B V f s :=
    { c := fun x => chartAt E x.val
      mem := fun x => mem_chart_source _ _
      forward := fun _ => contMDiffOn_chart
      inverse := fun _ => contMDiffOn_chart_symm
      maps := fun x t ht => (hm x t ht).1
      projects := fun x t ht => (hm x t ht).2
      linear := fun x y hy v => complexJ_mfderiv
        ((mdifferentiable_chart (I := 𝓘(ℂ,E)) x.val).mdifferentiableAt hy)
        ((mdifferentiable_chart (I := 𝓘(ℝ,E)) x.val).mdifferentiableAt hy) v }
  exact ⟨C.charts,C.manifold,fun x => (C.restrict x).source,fun x => (C.restrict x).reads⟩

private def levelData : LevelData P.f s (fun x => (A.atPoint x).e) := by
  let f := P.f
  have hp := A.projects
  have hm := A.toCover.manifold
  let _ := A.toCover.charts
  exact dataOfProjection (V := V) f s hp

/-- The fiber atlas obtained by restricting the adapted charts. -/
@[instance_reducible]
def levelCharts : ChartedSpace V Level := (A.levelData s).charts

theorem levelManifold : letI := A.levelCharts s
    IsManifold 𝓘(ℂ,V) 1 Level := (A.levelData s).manifold

variable (hA : A.toCover.Smooth)

include hA in
/-- Smoothness of the inclusion in the original real atlas. -/
theorem inclusion_smooth : letI := A.levelCharts s
    ContMDiff 𝓘(ℝ,V) 𝓘(ℝ,E) ∞ incl := by
  let _ := A.levelCharts s
  let _ := A.levelManifold s
  let _ := realBaseSmooth V Level
  intro x
  let r := chartAt V x
  let c := A.atPoint x.val
  let a (z : V) := (chartAt B s s,z)
  have hf : ContMDiffOn 𝓘(ℝ,V) 𝓘(ℝ,V) ∞ r r.source :=
    contMDiffOn_chart (x := x)
  have ha : ContMDiff 𝓘(ℝ,V) 𝓘(ℝ,E) ∞ a := (contDiff_const.prodMk contDiff_id).contMDiff
  have hm : Set.MapsTo (a ∘ r) r.source c.e.target := by
    intro y hy
    change (chartAt B s s,r y) ∈ c.e.target
    erw [← (A.levelData s).reads x y hy]
    change y ∈ (chartAt V x).source at hy
    erw [(A.levelData s).source x] at hy
    exact c.e.map_source hy
  have hs : ContMDiffOn 𝓘(ℝ,V) 𝓘(ℝ,E) ∞ incl r.source := by
    apply ((c.smooth_symm (hA x.val)).comp (ha.comp_contMDiffOn hf) hm).congr
    intro y hy
    change y.val = c.e.symm (chartAt B s s,r y)
    erw [← (A.levelData s).reads x y hy]
    change y ∈ (chartAt V x).source at hy
    erw [(A.levelData s).source x] at hy
    exact (c.e.left_inv hy).symm
  exact hs.contMDiffAt (r.open_source.mem_nhds (mem_chart_source V x))

include hA in
/-- The differential of the level inclusion is the vertical coordinate
injection in the adapted chart. -/
theorem inclusion_velocity (x : Level) (v : V) : letI := A.levelCharts s
    D E E (A.atPoint x.val).e x.val (D V E incl x v) = (0,v) := by
  let _ := A.levelCharts s
  let _ := A.levelManifold s
  let _ := realBaseSmooth V Level
  let r := chartAt V x
  let c := A.atPoint x.val
  have hf : ContMDiffOn 𝓘(ℝ,V) 𝓘(ℝ,V) ∞ r r.source :=
    contMDiffOn_chart (x := x)
  have hx : x ∈ r.source := mem_chart_source V x
  have he : c.e ∘ incl =ᶠ[𝓝 x] (fun t : V => (chartAt B s s,t)) ∘ r :=
    (r.open_source.eventually_mem hx).mono ((A.levelData s).reads x)
  have hd := he.mfderiv_eq (I := 𝓘(ℝ,V)) (I' := 𝓘(ℝ,E))
  have hc := (c.forward x.val (A.mem x.val)).mdifferentiableAt one_ne_zero
  have hi := (A.inclusion_smooth s hA x).mdifferentiableAt (by simp)
  have hr := (hf.contMDiffAt (r.open_source.mem_nhds hx)).mdifferentiableAt (by simp)
  have ht : HasFDerivAt (fun t : V => (chartAt B s s,t))
      (ContinuousLinearMap.inr ℝ B V) (r x) :=
    (hasFDerivAt_const _ _).prodMk (hasFDerivAt_id _)
  rw [mfderiv_comp x hc hi, mfderiv_comp x ht.differentiableAt.mdifferentiableAt hr,
    mfderiv_eq_fderiv, ht.fderiv] at hd
  refine (DFunLike.congr_fun hd v).trans ?_
  change ((0 : B),D V V (chartAt V x) x v) = _
  rw [center_chart_derivative]

include hA in
theorem inclusion_vertical (x : Level) (v : V) : letI := A.levelCharts s
    D V E incl x v ∈ verticalSpace B V P.f x.val := by
  let _ := A.levelCharts s
  have he : P.f ∘ incl = fun _ => s := funext fun y => y.property
  have hd := mfderiv_comp x ((P.smooth x.val).mdifferentiableAt (by simp))
    ((A.inclusion_smooth s hA x).mdifferentiableAt (by simp))
  rw [he,mfderiv_const] at hd
  exact (DFunLike.congr_fun hd v).symm

include hA in
theorem inclusion_injective (x : Level) : letI := A.levelCharts s
    Function.Injective (D V E incl x) := by
  let _ := A.levelCharts s
  intro v w he
  have hv := A.inclusion_velocity s hA x v
  rw [he, A.inclusion_velocity s hA x w] at hv
  exact congrArg Prod.snd hv.symm

include hA in
theorem inclusion_complex (x : Level) (v : V) : letI := A.levelCharts s
    D V E incl x (Complex.I • v) =
      (P.J x.val ⟨D V E incl x v,A.inclusion_vertical s hA x v⟩).val := by
  let _ := A.levelCharts s
  let c := A.atPoint x.val
  let k : verticalSpace B V P.f x.val := ⟨D V E incl x v,A.inclusion_vertical s hA x v⟩
  have he : (P.J x.val k).val = J.endomorphism x.val (D V E incl x v) :=
    (J.vertical x.val k).symm
  change D V E incl x (Complex.I • v) = (P.J x.val k).val
  rw [he]
  apply (c.left (A.mem x.val)).injective
  rw [c.cr _ (A.mem x.val)]
  change D E E (A.atPoint x.val).e x.val (D V E incl x (Complex.I • v)) =
    Complex.I • D E E (A.atPoint x.val).e x.val (D V E incl x v)
  rw [A.inclusion_velocity s hA, A.inclusion_velocity s hA]
  simp

variable {W : Subfibrations.TwoForm (B × V) X}

/-- The fiber, in its induced charted structure, realizes the original
vertical tangent metric. Only this one level must be positive. -/
def levelSlice (hA : A.toCover.Smooth) (hs : SmoothTwo W)
    (ht : ∀ x, P.f x = s → ∀ v w : verticalSpace B V P.f x,
      val W x ![(P.J x v).val,(P.J x w).val] = val W x ![v.val,w.val])
    (hp : ∀ x, P.f x = s → ∀ v : verticalSpace B V P.f x, v ≠ 0 →
      0 < val W x ![v.val,(P.J x v).val]) : letI := A.levelCharts s
    FiberSlice V Level P.f s W := by
  let _ := A.levelCharts s
  refine ⟨Equiv.refl _, A.inclusion_smooth s hA, SmoothTwo.pull (A.inclusion_smooth s hA) hs,
    ?_, ?_⟩
  · intro y
    change ∀ v w : V, val (pullTwo V incl W) y ![Complex.I • v,Complex.I • w] =
      val (pullTwo V incl W) y ![v,w]
    intro v w
    rw [val_pull, val_pull, A.inclusion_complex s hA, A.inclusion_complex s hA]
    exact ht y.val y.property _ _
  rintro ⟨y,v⟩ hv
  let a : V := v
  change 0 < val (pullTwo V incl W) y ![a,Complex.I • a]
  rw [val_pull, A.inclusion_complex s hA]
  refine hp y.val y.property ⟨D V E incl y a,A.inclusion_vertical s hA y a⟩ ?_
  intro hz
  have he : D V E incl y a = 0 := congrArg Subtype.val hz
  exact hv (A.inclusion_injective s hA y (he.trans (map_zero _).symm))

include hA in
/-- Remark 3.9 on a compact, nonempty level set. -/
theorem not_exact (hc : IsCompact (P.f ⁻¹' {s}))
    (hn : 0 < Module.finrank ℂ V)
    (ht : ∀ x, P.f x = s → ∀ v w : verticalSpace B V P.f x,
      val W x ![(P.J x v).val,(P.J x w).val] = val W x ![v.val,w.val])
    (hp : ∀ x, P.f x = s → ∀ v : verticalSpace B V P.f x, v ≠ 0 →
      0 < val W x ![v.val,(P.J x v).val]) : ¬ ExactTwo W := by
  intro he
  let _ := A.levelCharts s
  let _ := A.levelManifold s
  let _ : CompactSpace Level := isCompact_iff_compactSpace.mp hc
  obtain ⟨x,hx⟩ := P.surjective s
  let _ : Nonempty Level := ⟨⟨x,hx⟩⟩
  let _ : SecondCountableTopology Level :=
    (Topology.IsEmbedding.subtypeVal (p := fun x => P.f x = s)).secondCountableTopology
  exact (A.levelSlice s hA he.smooth ht hp).not_exact hn he

end BaseCover

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F]
    [IsScalarTower ℝ ℂ F] [FiniteDimensional ℂ F]
    {C : Cover J.endomorphism F} {W : Subfibrations.TwoForm (B × V) X}

/-- No fiber atlas or parametrization is required. The vertical type
and positivity conditions are imposed only along the specified fiber. -/
theorem not_exact_of_compact_level (hC : C.Smooth) (s : S)
    (hc : IsCompact (P.f ⁻¹' {s}))
    (hn : 0 < Module.finrank ℂ V)
    (ht : ∀ x, P.f x = s → ∀ v w : verticalSpace B V P.f x,
      val W x ![(P.J x v).val,(P.J x w).val] = val W x ![v.val,w.val])
    (hp : ∀ x, P.f x = s → ∀ v : verticalSpace B V P.f x, v ≠ 0 →
      0 < val W x ![v.val,(P.J x v).val]) : ¬ ExactTwo W := by
  obtain ⟨A,ha⟩ := baseCover_exists C
  exact A.not_exact s (ha hC) hc hn ht hp

/-- In an ordinary holomorphic family the ambient manifold atlas suffices. -/
theorem not_exact_of_holomorphic_level [IsManifold 𝓘(ℂ,B × V) 1 X]
    (hf : MDifferentiable 𝓘(ℂ,B × V) 𝓘(ℂ,B) P.f)
    (hv : ∀ x (v : verticalSpace B V P.f x), (P.J x v).val =
      Complex.I • (show B × V from v.val)) (s : S)
    (hc : IsCompact (P.f ⁻¹' {s}))
    (hn : 0 < Module.finrank ℂ V)
    (ht : ∀ x, P.f x = s → ∀ v w : verticalSpace B V P.f x,
      val W x ![(P.J x v).val,(P.J x w).val] = val W x ![v.val,w.val])
    (hp : ∀ x, P.f x = s → ∀ v : verticalSpace B V P.f x, v ≠ 0 →
      0 < val W x ![v.val,(P.J x v).val]) : ¬ ExactTwo W :=
  not_exact_of_compact_level (preferredCover_smooth (holomorphicJ P hf hv)
    (fun _ _ => rfl)) s hc hn ht hp

end NonlinearBKNMorphism.Graphs

namespace NonlinearBKNMorphism.Vanishing.PotentialSection

open Bochner Coupling.Global Graphs Graphs.ComplexCoordinates
open NzLean.DifferentialGeometry.Bundle214 NzLean.ComplexGeometry.Definition21
open ComplexFiberBundle.Geometry.DolbeaultOperators
open scoped Manifold ContDiff

universe u v w z

variable {B V : Type u} {X : Type v} {S : Type w} {Y : Type z}
  [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedSpace ℂ B]
  [IsScalarTower ℝ ℂ B] [FiniteDimensional ℂ B]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedSpace ℂ V] [IsScalarTower ℝ ℂ V]
  [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace (B × V) X] [IsManifold 𝓘(ℝ, B × V) ∞ X]
  [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  [ChartedSpace B S] [IsManifold 𝓘(ℂ, B) 1 S]
  [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y]
  [ChartedSpace V Y] [IsManifold 𝓘(ℝ, V) ∞ Y]
  {P : ComplexFiberBundleOver B V X S Y} {d : QuotientDbar P}
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F]
  [IsScalarTower ℝ ℂ F] [FiniteDimensional ℂ F]
  {C : Cover (dolbeaultJ P d).endomorphism F} {φ : X → ℝ}

/-- Under the assumptions on the potential, no positive-dimensional
fiber is compact. -/
theorem noncompact_fiber (hC : C.Smooth) (hφ : ContMDiff 𝓘(ℝ,B × V) 𝓘(ℝ,ℝ) ∞ φ)
    (hp : SymplecticLift.Positive P (form P d φ)) (hn : 0 < Module.finrank ℂ V)
    (s : S) : ¬ IsCompact (P.f ⁻¹' {s}) := by
  intro hc
  exact not_exact_of_compact_level (W := form P d φ) hC s hc hn
    (fun x _ => SymplecticLift.vertical_type (typeEleven hC hφ) x)
    (fun x _ => hp x) (exact_form hC hφ)

end NonlinearBKNMorphism.Vanishing.PotentialSection
