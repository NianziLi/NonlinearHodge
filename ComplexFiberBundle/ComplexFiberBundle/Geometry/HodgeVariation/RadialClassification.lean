import ComplexFiberBundle.Geometry.HodgeVariation.ProjectiveImageRegularity
import ComplexFiberBundle.Geometry.HodgeVariation.OpenProjectiveFamily
import ComplexFiberBundle.Geometry.HodgeVariation.OpenFiberCoordinates
import ComplexFiberBundle.Geometry.HodgeVariation.CurveDimensionStrata
import ComplexFiberBundle.Geometry.HodgeVariation.ProjectiveRegularTrial
import ComplexFiberBundle.Geometry.HodgeVariation.UniformMarkedClassification
import ComplexFiberBundle.Geometry.HodgeVariation.ProjectiveFamilyClassification
noncomputable section

open Set Filter Topology
open scoped ContDiff Manifold

namespace ComplexFiberBundle.Geometry.HodgeVariation.SurfaceMarking.RadialMark
open MarkedAtlas
open NzLean.VariationNonabelianHodgeStructure.RadialCoordinates

open NzLean.VariationNonabelianHodgeStructure
open DeRhamCharts DiskParametrix.Projective

set_option maxHeartbeats 2400000
variable {X S : Type*} [TopologicalSpace X] [TopologicalSpace S] {f : X → S}
  (A : SmoothProjectiveCurves f) (hn : ∀ t, Nonempty (CurveFiber f t))
  {s t : S}

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]

set_option synthInstance.maxHeartbeats 250000

variable {r : ℝ}
variable (oU : IsOpen ((A.localChart s).neighborhood r)) (hs : s ∈ ((A.localChart s).neighborhood r))
variable (hd : ∀ t, (openFamily A hn ((A.localChart s).neighborhood r) oU).baseDimension t = A.baseDimension s)


/-- The joint smoothness concerns the true marked family over the whole
coordinate ball, with the restricted projective real structure. -/
theorem joint_forward {T : ProductChart (A.localChart s).charts r} (m : Marking f s ((A.localChart s).neighborhood r))
    (h : (A.localChart s).Realizes hs T m.chart) :
    let _ := charts A hn s
    let _ := smoothCharts (CurveFiber f s)
    let _ := baseCharts (openFamily A hn ((A.localChart s).neighborhood r) oU) hd
    let _ := totalCharts (openFamily A hn ((A.localChart s).neighborhood r) oU) hd
    ContMDiff (M' := ↥(f ⁻¹' ((A.localChart s).neighborhood r))) ((𝓘(ℝ,Base (A.baseDimension s))).prod (𝓘(ℝ,Plane)))
      𝓘(ℝ,Base (A.baseDimension s) × ℂ) ∞ m.chart := by
  intro hX hSurf hB hY
  let model₀ := 𝓘(ℝ,Base (A.baseDimension s))
  let model₁ := model₀.prod 𝓘(ℝ,Plane)
  have hsource : ∀ t, t ∈ ((openFamily A hn ((A.localChart s).neighborhood r) oU).localChart (⟨s,hs⟩ : ↥((A.localChart s).neighborhood r))).e.source := fun t => t.property.1
  have hb : ContMDiff model₁ model₀ ∞ (fun z : ↥((A.localChart s).neighborhood r) × CurveFiber f s => (A.localChart s).e z.1.val) :=
    (base_real (openFamily A hn ((A.localChart s).neighborhood r) oU) hd (⟨s,hs⟩ : ↥((A.localChart s).neighborhood r)) hsource).comp contMDiff_fst
  have hj : ContMDiff model₁ 𝓘(ℝ,Mat (A.projectiveDimension s)) ∞
      (fun z : ↥((A.localChart s).neighborhood r) × CurveFiber f s => (A.localChart s).j z.2.val) :=
    (smooth_projector A hn s).comp contMDiff_snd
  have hf := smooth_restricted (hb.prodMk_space hj) T.smooth
    (fun z => ⟨z.1.property.2,z.2.val,by rw [z.2.property]; exact (A.localChart s).mem,
      by rw [z.2.property,(A.localChart s).center],rfl⟩)
  apply of_image_real (openFamily A hn ((A.localChart s).neighborhood r) oU) hd (⟨s,hs⟩ : ↥((A.localChart s).neighborhood r)) hsource m.chart (m.forward.subtype_mk (fun z => (m.chart z).property))
  have he : imageCoordinates (openFamily A hn ((A.localChart s).neighborhood r) oU) (⟨s,hs⟩ : ↥((A.localChart s).neighborhood r)) ∘ m.chart =
      fun z => ((A.localChart s).e z.1.val,T.F ((A.localChart s).e z.1.val,(A.localChart s).j z.2.val)) := by
    funext z
    exact Prod.ext (congrArg (A.localChart s).e (h.1 z)) (h.2.2.1 z)
  rw [he]
  exact hb.prodMk_space hf

theorem joint_backward {T : ProductChart (A.localChart s).charts r} (m : Marking f s ((A.localChart s).neighborhood r))
    (h : (A.localChart s).Realizes hs T m.chart) :
    let _ := charts A hn s
    let _ := smoothCharts (CurveFiber f s)
    let _ := totalCharts (openFamily A hn ((A.localChart s).neighborhood r) oU) hd
    ContMDiff (M := ↥(f ⁻¹' ((A.localChart s).neighborhood r))) 𝓘(ℝ,Base (A.baseDimension s) × ℂ) 𝓘(ℝ,Plane) ∞
      (fun y => (m.chart.symm y).2) := by
  intro hX hSurf hY
  have hsource : ∀ t, t ∈ ((openFamily A hn ((A.localChart s).neighborhood r) oU).localChart (⟨s,hs⟩ : ↥((A.localChart s).neighborhood r))).e.source := fun t => t.property.1
  apply smooth_into_center (M := ↥(f ⁻¹' ((A.localChart s).neighborhood r))) A hn m.inverse
  have hG := smooth_restricted (image_real (openFamily A hn ((A.localChart s).neighborhood r) oU) hd (⟨s,hs⟩ : ↥((A.localChart s).neighborhood r)) hsource) T.inverseSmooth
    (fun y => ⟨y.property.2,y.val,y.property.1,rfl,rfl⟩)
  exact hG.congr (fun y => h.2.2.2.2 y)

end ComplexFiberBundle.Geometry.HodgeVariation.SurfaceMarking.RadialMark

end

noncomputable section

open Set Filter Topology
open scoped ContDiff Manifold

namespace ComplexFiberBundle.Geometry.HodgeVariation.SurfaceMarking.RadialMark
open MarkedAtlas
open NzLean.VariationNonabelianHodgeStructure.RadialCoordinates

open NzLean.VariationNonabelianHodgeStructure
open DeRhamCharts DiskParametrix.Projective

set_option maxHeartbeats 2400000
variable {X S : Type*} [TopologicalSpace X] [TopologicalSpace S] {f : X → S}
  (A : SmoothProjectiveCurves f) (hn : ∀ t, Nonempty (CurveFiber f t))
  {s t : S}

set_option synthInstance.maxHeartbeats 250000

open MarkedClassification

variable {r : ℝ}
local notation "U" => (Presentation.neighborhood (SmoothProjectiveCurves.localChart A s) r)
variable (oU : IsOpen U) (hs : s ∈ U)
local notation "R" => (openFamily A hn U oU)
local notation "N" => (open_nonempty f hn U)


theorem common_dimension (ho : IsOpen U) : ∀ t, (openFamily A hn U ho).baseDimension t = A.baseDimension s :=
  openFamily_dimension A hn U ho (fun _ ht => baseDimension_const_on_chart A s ht.1)

theorem separated (s : S) (r : ℝ) :
    T2Space ↥(f ⁻¹' (A.localChart s).neighborhood r) := by
  let P := A.localChart s
  let Q := ↥(f ⁻¹' P.neighborhood r)
  let k := fun x : Q => (P.e (f x.val),P.j x.val)
  have hc : Continuous k :=
    (P.e.continuousOn.comp_continuous (A.continuous.comp continuous_subtype_val)
      (fun x => x.property.1)).prodMk
        (P.continuous_j.comp_continuous continuous_subtype_val (fun x => x.property.1))
  have hi : Function.Injective k := by
    intro x y h
    exact Subtype.ext ((P.recover _ x.property.1).symm.trans
      ((congrArg P.decode h).trans (P.recover _ y.property.1)))
  exact T2Space.of_injective_continuous hi hc

def marking {V : Set S} (m : Marking f s V) (u : ↥V) :
    CurveFiber f s ≃ₜ CurveFiber (openProjection f V) u :=
  (m.fiber u).trans (openFiber f V u).symm


end ComplexFiberBundle.Geometry.HodgeVariation.SurfaceMarking.RadialMark

end

noncomputable section

open Set Filter Topology
open scoped ContDiff Manifold

namespace ComplexFiberBundle.Geometry.HodgeVariation.SurfaceMarking.RadialMark
open MarkedAtlas
open NzLean.VariationNonabelianHodgeStructure.RadialCoordinates

open NzLean.VariationNonabelianHodgeStructure
open DeRhamCharts DiskParametrix.Projective DiskParametrix.ProductComparison
open MarkedClassification MarkedPoints MarkedSeparation MarkedGluing

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

universe u v
variable {X : Type u} {S : Type v} [TopologicalSpace X] [TopologicalSpace S] {f : X → S}
  (A : SmoothProjectiveCurves f)

/-- The marking, the projective model, the classifying map and the
marked pullback isomorphism use one common open coordinate ball. -/
theorem radial_classification (s : S) (g : ℕ) (hg : 2 ≤ g)
    (genus : ∀ t, HasGenus (CurveFiber f t) g) :
    let hn := Common.fiber_nonempty (f := f) (fun t => ⟨g,hg,genus t⟩)
    let _ := charts A hn s
    let _ := smoothCharts (CurveFiber f s)
    let o := orientation (atlas A hn s)
    let V := Fin (3*g-3) → ℂ
    let L := V × ℂ
    let W := Base (A.baseDimension s)
    let P := A.localChart s
    ∃ (_tb : TopologicalSpace ↥(smoothClasses.{u,u} o))
      (_cb : ChartedSpace V ↥(smoothClasses.{u,u} o))
      (_tt : TopologicalSpace (TotalSpace.{u,u} o))
      (_ct : ChartedSpace L (TotalSpace.{u,u} o)),
      T2Space ↥(smoothClasses.{u,u} o) ∧ IsManifold 𝓘(ℂ,V) 1 ↥(smoothClasses.{u,u} o) ∧
      T2Space (TotalSpace.{u,u} o) ∧ IsManifold 𝓘(ℂ,L) 1 (TotalSpace.{u,u} o) ∧
      ContMDiff 𝓘(ℂ,L) 𝓘(ℂ,V) 1 (base.{u,u} o) ∧
      ∃ r : ℝ, 0 < r ∧ Metric.ball (0 : W) r ⊆ P.e.target ∧
      ∃ (oU : IsOpen (P.neighborhood r)) (hs : s ∈ P.neighborhood r)
        (T : ProductChart P.charts r) (M : Marking f s (P.neighborhood r)),
        P.Realizes hs T M.chart ∧ (∀ x, M.fiber ⟨s,hs⟩ x = x) ∧
        let U := P.neighborhood r
        let R := openFamily A hn U oU
        let n := open_nonempty f hn U
        let hd := common_dimension A hn oU
        let _ := baseCharts R hd
        let _ := totalCharts R hd
        let _ := charts R n
        ∃! φ : ↥U → ↥(smoothClasses.{u,u} o), ContMDiff 𝓘(ℂ,W) 𝓘(ℂ,V) 1 φ ∧
          ∃! e, MarkedIso W (W × ℂ) L (atlas R n) (marking M) φ e := by
  intro hn cX cSurf o V L W P
  obtain ⟨r,hr,he,oU,hs,T,M,hM,hfix,hm⟩ := radial_marking A s g hg genus
  let U := P.neighborhood r
  let R := openFamily A hn U oU
  let n := open_nonempty f hn U
  let hd := common_dimension A hn oU
  let _ := baseCharts R hd
  let _ := totalCharts R hd
  let _ := charts R n
  let _ := separated A s r
  let _ : T2Space (CurveFiber f s) := (openFiber f U ⟨s,hs⟩).t2Space
  let _ : CompactSpace (CurveFiber f s) :=
    (ComplexFiberBundle.Geometry.PeriodMaps.CompactFamilyCharts.compact_regular A s).1
  obtain ⟨tb,cb,tt,ct,hb,hb',ht,ht',hp,H⟩ := classify_projective_of_regular
    (classify_regular_trials.{u,u,v} o (genus s) hg)
  have val (u : ↥U) (x : CurveFiber f s) : (marking M u x).val = M.chart (u,x) :=
    Subtype.ext rfl
  have smooth := joint_forward A hn oU hs hd M hM
  have inverse := joint_backward A hn oU hs hd M hM
  refine ⟨tb,cb,tt,ct,hb,hb',ht,ht',hp,r,hr,he,oU,hs,T,M,hM,hfix,?_⟩
  refine H ↥U ↥(f ⁻¹' U) (openProjection f U) R (A.baseDimension s) hd n
    (marking M) ?_ ?_ (fun y => (M.chart.symm y).2) ?_ inverse
  · intro u
    exact open_direct A hn oU u (o := o) (m := M.fiber u) (hm u)
  · exact smooth.congr (fun z => val z.1 z.2)
  · intro u x
    change (M.chart.symm (marking M u x).val).2 = x
    rw [val,M.chart.symm_apply_apply]

end ComplexFiberBundle.Geometry.HodgeVariation.SurfaceMarking.RadialMark

end
