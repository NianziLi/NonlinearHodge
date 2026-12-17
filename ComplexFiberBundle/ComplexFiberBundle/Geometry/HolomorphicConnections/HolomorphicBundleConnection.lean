import ComplexFiberBundle.Geometry.HolomorphicConnections.RelativeConnectionExistence
import ComplexFiberBundle.Cohomology.Dolbeault.CanonicalImageTheorem
import ComplexFiberBundle.Geometry.AdaptedFrames.AdaptedChartDerivatives
import Mathlib.Topology.FiberBundle.Trivialization

/-! # Relative holomorphic connections on holomorphic fiber bundles -/

set_option quotPrecheck false
noncomputable section

open TopologicalSpace Filter
open scoped Manifold Topology

namespace NonlinearHodge.PaperGeometry

open CoverDolbeault AdaptedFrames

universe u
variable {X S Y E B V κ : Type u}
  [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup B] [NormedSpace ℂ B]
  [NormedAddCommGroup V] [NormedSpace ℂ V] [TopologicalSpace X] [ChartedSpace E X]
  [TopologicalSpace S] [ChartedSpace B S] [IsManifold 𝓘(ℂ,B) 1 S]
  [TopologicalSpace Y] [ChartedSpace V Y] [IsManifold 𝓘(ℂ,V) 1 Y]
  {f : X → S}

/-- Biholomorphic product parametrizations on the whole inverse images of
a cover of the base. The model fiber is an arbitrary complex manifold. -/
structure HolomorphicProductCover (f : X → S) (Y : Type u) [TopologicalSpace Y] [ChartedSpace V Y]
    (κ : Type u) where
  opens : κ → Opens S
  covers : ∀ s : S, ∃ j, s ∈ opens j
  triv : κ → OpenPartialHomeomorph X (S × Y)
  source : ∀ j, (triv j).source = f ⁻¹' (opens j : Set S)
  first : ∀ j x, x ∈ (triv j).source → (triv j x).1 = f x
  holomorphic : ∀ j, (triv j).MDifferentiable 𝓘(ℂ,E) (𝓘(ℂ,B).prod 𝓘(ℂ,V))

namespace HolomorphicProductCover
/-- A covering family of Mathlib bundle trivializations with biholomorphic
coordinate maps gives precisely the product parametrizations used below. -/
def ofTrivializations (t : κ → Bundle.Trivialization Y f) (cover : ∀ s, ∃ j, s ∈ (t j).baseSet)
    (hol : ∀ j, (t j).toOpenPartialHomeomorph.MDifferentiable 𝓘(ℂ,E) (𝓘(ℂ,B).prod 𝓘(ℂ,V))) :
    HolomorphicProductCover (E := E) (B := B) (V := V) f Y κ where
  opens j := ⟨_,(t j).open_baseSet⟩
  covers := cover
  triv j := (t j).toOpenPartialHomeomorph
  source j := (t j).source_eq
  first j _ hx := (t j).coe_fst hx
  holomorphic := hol

variable (P : HolomorphicProductCover (E := E) (B := B) (V := V) f Y κ)
local notation "b" => (fun i : κ × X => chartAt B (f i.2))
local notation "v" => (fun i : κ × X => chartAt V ((P.triv i.1 i.2).2))
local notation "chart" => (fun i : κ × X => (P.triv i.1).trans ((b i).prod (v i)))

include P
/-- Refining each product parametrization by ordinary charts on the base
and the model fiber constructs an adapted atlas and its whole-fiber base
cover. Horizontal directions agree in every overlap of the refinement. -/
theorem exists_product_atlas :
    ∃ (U : OpenCover X (κ × X)) (k : Atlas (E := E) (B := B) f U V),
      k.InverseHolomorphic ∧ Nonempty (Atlas.BaseProductCover (κ := κ) k) := by
  classical
  have center (j : κ) (x : X) (hj : f x ∈ P.opens j) : x ∈ (chart (j,x)).source := by
    have h : x ∈ (P.triv j).source := by rwa [P.source]
    exact ⟨h, (P.first j x h).symm ▸ mem_chart_source B (f x),
      mem_chart_source V ((P.triv j x).2)⟩
  let U : OpenCover X (κ × X) := ⟨fun i => ⟨(chart i).source,(chart i).open_source⟩, by
    intro x
    obtain ⟨j,hj⟩ := P.covers (f x)
    exact ⟨(j,x),center j x hj⟩⟩
  have charts (i : κ × X) : (chart i).MDifferentiable 𝓘(ℂ,E) (𝓘(ℂ,B).prod 𝓘(ℂ,V)) := by
    apply (P.holomorphic i.1).trans
    have hb := mdifferentiable_chart (I := 𝓘(ℂ,B)) (f i.2)
    have hv := mdifferentiable_chart (I := 𝓘(ℂ,V)) ((P.triv i.1 i.2).2)
    exact ⟨fun y hy => ((hb.mdifferentiableAt hy.1).prodMap' (hv.mdifferentiableAt hy.2)).mdifferentiableWithinAt,
      fun y hy => ((hb.mdifferentiableAt_symm hy.1).prodMap' (hv.mdifferentiableAt_symm hy.2)).mdifferentiableWithinAt⟩
  have inBase (i : κ × X) (x : U.U i) : f x.val ∈ (b i).source := by
    have h := x.property
    change x.val ∈ (chart i).source at h
    rw [← P.first _ _ h.1]
    exact h.2.1
  have adapted (i : κ × X) (x : U.U i) : (chart i x.val).1 = b i (f x.val) := by
    have h := x.property
    change x.val ∈ (chart i).source at h
    change b i ((P.triv i.1 x.val).1) = _
    rw [P.first _ _ h.1]
  let k := Atlas.ofBiholomorphicCharts f U chart b (fun _ => rfl) inBase adapted charts
    (fun i => mdifferentiable_chart (I := 𝓘(ℂ,B)) (f i.2))
  refine ⟨U,k,?_,⟨⟨P.opens,P.covers,fun j => {i | i.1 = j},?_,?_⟩⟩⟩
  · intro i y
    have d := (charts i).mdifferentiableAt_symm ((chart i).map_source y.property)
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at d
    exact d
  · intro j x hx
    exact ⟨(j,x),rfl,center j x hx⟩
  · intro j i a hi ha x _ xi xa w
    have hi' : i.1 = j := hi
    have ha' : a.1 = i.1 := ha.trans hi'.symm
    let q := P.triv i.1 x
    have hci : q.2 ∈ (v i).source := (show x ∈ (chart i).source from xi).2.2
    have hca : q.2 ∈ (v a).source := by
      have d := (show x ∈ (chart a).source from xa).2.2
      simpa only [ha'] using! d
    let ψ := v a ∘ (v i).symm
    apply k.horizontal_transition_of_product_germ i a x xi xa ψ _ _ w
    · have hl := (mdifferentiable_chart (I := 𝓘(ℂ,V)) ((P.triv a.1 a.2).2)).mdifferentiableAt hca
      have hr := (mdifferentiable_chart (I := 𝓘(ℂ,V)) ((P.triv i.1 i.2).2)).mdifferentiableAt_symm
        ((v i).map_source hci)
      apply mdifferentiableAt_iff_differentiableAt.mp
      exact hl.comp_of_eq _ hr ((v i).left_inv hci)
    · filter_upwards [(U.U i).isOpen.mem_nhds xi] with y hy
      have hiy : (P.triv i.1 y).2 ∈ (v i).source := (show y ∈ (chart i).source from hy).2.2
      change v a (P.triv a.1 y).2 = v a ((v i).symm (v i (P.triv i.1 y).2))
      rw [(v i).left_inv hiy,ha']

variable [NormedSpace ℝ B] [IsScalarTower ℝ ℂ B] [NormedSpace ℝ V] [IsScalarTower ℝ ℂ V]
  [FiniteDimensional ℂ B] [FiniteDimensional ℂ V]

/-- Every holomorphically locally trivial fiber bundle over a Hausdorff,
σ-compact base has a relatively holomorphic connection. -/
theorem exists_relatively_holomorphic_connection [T2Space S] [SigmaCompactSpace S] :
    ∃ (U : OpenCover X (κ × X)) (k : Atlas (E := E) (B := B) f U V)
      (hinv : k.InverseHolomorphic) (n : (k.imageCalculus hinv).PureConnection),
      (k.imageCalculus hinv).RelativelyHolomorphic n := by
  obtain ⟨U,k,h,⟨prod⟩⟩ := P.exists_product_atlas
  obtain ⟨n,hn⟩ := (k.imageCalculus h).exists_relative_of_baseProductCover rfl prod
  exact ⟨U,k,h,n,hn⟩

omit P in
/-- The bundle statement directly in terms of Mathlib's usual local
trivializations. Biholomorphy is the complex-analytic bundle hypothesis. -/
theorem exists_of_trivializations [T2Space S] [SigmaCompactSpace S]
    (t : κ → Bundle.Trivialization Y f) (cover : ∀ s, ∃ j, s ∈ (t j).baseSet)
    (hol : ∀ j, (t j).toOpenPartialHomeomorph.MDifferentiable 𝓘(ℂ,E) (𝓘(ℂ,B).prod 𝓘(ℂ,V))) :
    ∃ (U : OpenCover X (κ × X)) (k : Atlas (E := E) (B := B) f U V)
      (hinv : k.InverseHolomorphic) (n : (k.imageCalculus hinv).PureConnection),
      (k.imageCalculus hinv).RelativelyHolomorphic n :=
  (ofTrivializations t cover hol).exists_relatively_holomorphic_connection

end HolomorphicProductCover
end NonlinearHodge.PaperGeometry