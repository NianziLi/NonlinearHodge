import NonlinearBKNMorphism.Geometry.HarmonicMetric.VerticalClass

/-!
# Independence of the vertical Chern form from projection coordinates

A projection chart may be changed at just one index. The resulting
Chern forms coincide away from that index by their local weight formula,
and hence everywhere by continuity on plots. At the changed center the
new curvature is computed by the chosen replacement chart. This also
handles unrelated covers with the same index set.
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
open NonlinearBKNMorphism.Linearization NonlinearBKNMorphism.Linearization.Curved

namespace NonlinearBKNMorphism.HarmonicMetric

set_option maxHeartbeats 1000000

universe u v w z
variable {B E : Type u} {X : Type v} {S : Type w} {Y : Type z}
  [NormedAddCommGroup B] [NormedSpace ℂ B] [FiniteDimensional ℂ B]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℝ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace (B × E) X] [IsManifold 𝓘(ℝ, B × E) ∞ X]
  [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  [ChartedSpace B S] [IsManifold 𝓘(ℂ, B) 1 S]
  [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y]
  [ChartedSpace E Y] [IsManifold 𝓘(ℝ, E) ∞ Y]
  {P : ComplexFiberBundleOver B E X S Y}
  {D : QuotientDbar P}

local notation "IB" => 𝓘(ℝ,B)
local notation "IC" => 𝓘(ℂ,B)

open NonlinearHodge.PaperGeometry
open NzLean.RelativelyKahlerFibrations.Definition42
open Graphs Graphs.ComplexCoordinates Bochner

namespace VerticalDet

variable (C : BaseCover (dolbeaultJ P D)) (hC : C.toCover.Smooth)
  (hD : RealizesDbar P D)

local notation "IM" => 𝓘(ℂ,B × E)
local notation "IR" => 𝓘(ℝ,B × E)

open Subfibrations Coupling.Global

local instance coverRealDim : FiniteDimensional ℝ B := FiniteDimensional.trans ℝ ℂ B

variable [IsManifold 𝓘(ℂ,B × E) 1 X]

omit [FiniteDimensional ℝ E] [T2Space X] [SecondCountableTopology X] in
private theorem away {ρ σ : Subfibrations.TwoForm (B × E) X}
    (hρ : SmoothTwo ρ) (hσ : SmoothTwo σ) (x : X)
    (he : ∀ p, p ≠ x → ρ p = σ p) : ρ x = σ x := by
  change val ρ x = val σ x
  rcases subsingleton_or_nontrivial (B × E) with hs|hn
  · ext v
    exact ((val ρ x).map_coord_zero 0 (Subsingleton.elim _ _)).trans
      ((val σ x).map_coord_zero 0 (Subsingleton.elim _ _)).symm
  let c := chartAt (B × E) x
  have hx : x ∈ c.source := mem_chart_source _ _
  have hy := c.map_source hx
  have hp : ContMDiffOn IR IR ∞ c.symm c.target := contMDiffOn_chart_symm
  have dρ := (regularity_plot hρ c.open_target hp).1.continuousOn.continuousAt
    (c.open_target.mem_nhds hy)
  have dσ := (regularity_plot hσ c.open_target hp).1.continuousOn.continuousAt
    (c.open_target.mem_nhds hy)
  have e : plot ρ c.symm =ᶠ[𝓝[≠] (c x)] plot σ c.symm := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds (c.open_target.mem_nhds hy),
      self_mem_nhdsWithin] with y hy' hn'
    have ne : c.symm y ≠ x := fun h => hn' ((c.right_inv hy').symm.trans (congrArg c h))
    ext v
    simp only [plot,he _ ne]
  have heq := tendsto_nhds_unique (dρ.continuousWithinAt (s := {c x}ᶜ)).tendsto
    ((dσ.continuousWithinAt (s := {c x}ᶜ)).tendsto.congr' e.symm)
  ext v
  let b := fun i => Coupling.Global.D (B × E) (B × E) c x (v i)
  have h := DFunLike.congr_fun heq ![b 0,b 1]
  rw [plot_eval,plot_eval,c.left_inv hx] at h
  dsimp only [b,c] at h
  erw [Line.Atlas.chart_inverse x x hx,Line.Atlas.chart_inverse x x hx] at h
  have hv : ![v 0,v 1] = v := by funext j; fin_cases j <;> rfl
  rwa [hv] at h

variable (R : BaseCover (dolbeaultJ P D)) (hR : R.toCover.Smooth)
    (g : FiberwiseKahlerMetric P)

private theorem same_chart (x : X) (he : (C.atPoint x).e = (R.atPoint x).e) :
    (detAtlas C hC hD g).c₁ x = (detAtlas R hR hD g).c₁ x := by
  have extp (a b : ProductChart P E) (ed : a.d = b.d) (ec : a.c = b.c) : a = b := by
    cases a
    cases b
    congr
  have hp : C.product hC x = R.product hR x := extp _ _ rfl he
  have hh : density C hC x g = density R hR x g := by
    funext y
    unfold density
    rw [hp,he]
  change -(4 * Real.pi)⁻¹ • levi (Real.log ∘ density C hC x g ∘
    (chartAt (B × E) x).symm) (chartAt (B × E) x x) =
    -(4 * Real.pi)⁻¹ • levi (Real.log ∘ density R hR x g ∘
      (chartAt (B × E) x).symm) (chartAt (B × E) x x)
  rw [hh]

theorem chern_cover :
    (detAtlas C hC hD g).c₁ = (detAtlas R hR hD g).c₁ := by
  classical
  funext x
  let A : X → BaseCover (dolbeaultJ P D) := fun p => if p = x then R else C
  have hA (p : X) : (A p).toCover.Smooth := by
    dsimp only [A]
    split <;> assumption
  let K : BaseCover (dolbeaultJ P D) := {
    atPoint p := (A p).atPoint p
    mem p := (A p).mem p
    projects p := (A p).projects p }
  have hK : K.toCover.Smooth := fun p => hA p p
  refine Eq.trans (b := (detAtlas K hK hD g).c₁ x)
    (away (detAtlas C hC hD g).smooth_c₁ (detAtlas K hK hD g).smooth_c₁ x ?_)
    (same_chart K hK hD R hR g x ?_)
  · intro p hp
    apply same_chart
    change (C.atPoint p).e = ((A p).atPoint p).e
    rw [show A p = C from ite_eq_right hp]
  · change ((A x).atPoint x).e = (R.atPoint x).e
    rw [show A x = R from ite_eq_left rfl]

theorem einstein_iff (l : ℝ) :
    Einstein C hC g l ↔ ∀ (x : X) (a b : verticalSpace B E P.f x),
      (detAtlas C hC hD g).c₁ x ![a.val,b.val] = l * g.omegaRel.form x a b := by
  refine ⟨fun h => chern_restricts C hC hD g h,?_⟩
  intro h i y hy a b
  obtain ⟨x,hx,rfl⟩ := (C.atPoint i).e.surjOn hy
  let c := C.product hC i
  obtain ⟨v,rfl⟩ := (c.frame hx).surjective a
  obtain ⟨w,rfl⟩ := (c.frame hx).surjective b
  exact (chern_vertical C hC hD i g hx v w).symm.trans
    ((h x (realRepresentative x v) (realRepresentative x w)).trans
      (congrArg (l * ·) (omega_frame g c hx v w).symm))

include hD in
theorem einstein_cover (l : ℝ) : Einstein C hC g l ↔ Einstein R hR g l := by
  rw [einstein_iff C hC hD,einstein_iff R hR hD,chern_cover C hC hD R hR g]

theorem change_cover_metric (k : FiberwiseKahlerMetric P) :
    ExactTwo ((detAtlas C hC hD g).c₁ - (detAtlas R hR hD k).c₁) := by
  rw [chern_cover C hC hD R hR g]
  exact change_exact R hR hD g k

variable [MeasurableSpace B] [BorelSpace B]
  [MeasurableSpace S] [BorelSpace S] [CompactSpace S]
  (Ω : TwoForm B S) (hΩ : Subfibrations.Hermitian (baseComplex B S) Ω)
  (u : SmoothSection B E P.f)

local instance coverBase : IsManifold IB ∞ S := realBaseSmooth B S

theorem degree_independent (hn : 0 < Module.finrank ℂ B)
    (hd : ClosedPowerOn Ω (Module.finrank ℂ B - 1)) (k : FiberwiseKahlerMetric P) :
    tangentDegree C hC hD g Ω hΩ u = tangentDegree R hR hD k Ω hΩ u := by
  rw [← degree_metric R hR hD g k Ω hΩ u hn hd]
  unfold tangentDegree
  rw [chern_cover C hC hD R hR g]

end VerticalDet
end NonlinearBKNMorphism.HarmonicMetric
