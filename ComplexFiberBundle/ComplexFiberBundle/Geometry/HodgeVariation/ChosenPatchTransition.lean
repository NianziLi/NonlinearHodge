import ComplexFiberBundle.Geometry.HodgeVariation.RadialPlotTransition
import ComplexFiberBundle.Geometry.HodgeVariation.RelativeBranchLift
import ComplexFiberBundle.Geometry.HodgeVariation.ChosenJointAtlas

noncomputable section
open Set Filter
open scoped Topology ContDiff
open NzLean.VariationNonabelianHodgeStructure
open NzLean.VariationNonabelianHodgeStructure.RadialCoordinates

namespace ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts.DifferentialModuli.Comparison.Universal
open OrbitDefect OrbitDefect.BundleTypes SmoothModel Isom
open OrbitDefect.Unramified

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

universe u v w l uE uO

variable {X : Type u} {S : Type v} {G : Type} [TopologicalSpace X] [TopologicalSpace S]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {d : ℕ} {e : OpenPartialHomeomorph G (Coord d)} {f : X → S}
    [T2Space G] [ConnectedSpace G]
    {A : SmoothProjectiveCurves f}
    {genus : ∀ r, ∃ g : ℕ, 2 ≤ g ∧ HasGenus (CurveFiber f r) g}
    {L : ComplexLieChart e}

namespace Relative


open OrbitDefect.JointReal


theorem actual_plots_stable (ss : SemisimpleGroup G)
    (R : ∀ s, RadialCoordinates A genus L s) (s : S) :
    ParamStable ((R s).actualPlots ss) :=
  sumPlots.stable (radial_plots_stable ss R s)

variable (A : SmoothProjectiveCurves f)
    (genus : ∀ r, ∃ g : ℕ, 2 ≤ g ∧ HasGenus (CurveFiber f r) g)
    (L : ComplexLieChart e)

local notation "R₀" => (chosen A genus L)
local notation "c₀" => (coordinates A genus L)
local notation "ℓ₀" => (compatible A genus L)

variable (ss : SemisimpleGroup G)
    {Y : ∀ s, bundleLabels A genus L s ss → Type l}

/-- The branch hypotheses are those of the marked joint atlas in the
chosen disk, together with the original smooth family charts and their
fixed-fiber convention. No lifting property is added. -/
theorem chosen_branch_families
    (χ : ∀ s (δ : bundleLabels A genus L s ss) b,
      Marked.GoodFiber (ℂ × Coord (LieCharts.ofComplex e L).dim) (rep δ).A (c₀ s b)
        (hodgeGroup L) 1 ≃ Y s δ)
    (K : Subgroup G) (σ : Cartan L K)
    (bg : Background ss R₀ c₀ χ K σ)
    (s : S) (hf : (R₀ s).FixedFibers ss)
    (ht : ∀ δ : bundleLabels A genus L s ss,
      let hg := (LieCharts.ofComplex e L).complexSemisimple ss
      let P := toModel (SmoothModel.rep δ).pr
      ∃ O : FiniteSlices.{uO,_} (Representatives.ambient hg (c₀ s) P),
        ChosenJointAtlas.{u,v,uE,uO} A genus L ss s δ O) :
    BranchFamilies ss R₀ s := by
  intro δ T v hv x
  obtain ⟨O,h⟩ := ht δ
  exact (ℓ₀ s).branch_lift ss δ O
    (branch_charts ss R₀ c₀ ℓ₀ χ K σ bg s hf δ) h.charts T v hv x

/-- Transition for comparison maps with values in the actual de Rham
quotient. The two maps may use different marked neighborhoods. They
are restrictions of the same global comparison with the same geometric
classes on overlaps. -/
theorem chosen_patch_transition
    (χ : ∀ s (δ : bundleLabels A genus L s ss) b,
      Marked.GoodFiber (ℂ × Coord (LieCharts.ofComplex e L).dim) (rep δ).A (c₀ s b)
        (hodgeGroup L) 1 ≃ Y s δ)
    (K : Subgroup G) (σ : Cartan L K)
    (bg : Background ss R₀ c₀ χ K σ)
    (s : S) (hf : (R₀ s).FixedFibers ss)
    (ht : ∀ δ : bundleLabels A genus L s ss,
      let hg := (LieCharts.ofComplex e L).complexSemisimple ss
      let P := toModel (SmoothModel.rep δ).pr
      ∃ O : FiniteSlices.{uO,_} (Representatives.ambient hg (c₀ s) P),
        ChosenJointAtlas.{u,v,uE,uO} A genus L ss s δ O)
    (m : Identified ss R₀) (t : S)
    (hp : let _ := naturalTopology ss R₀ m
          let _ := familyTopology (actualPlots ss R₀ s)
          Topology.IsOpenEmbedding (put ss R₀ m s))
    (hp' : let _ := naturalTopology ss R₀ m
           let _ := familyTopology (actualPlots ss R₀ t)
           Topology.IsOpenEmbedding (put ss R₀ m t))
    (F : Total ss R₀ ≃ DifferentialModuli.SmoothPart L (curveCoordinates A))
    (J : Actual ss R₀ s ≃ Part L A (R₀ s).N.domain)
    (J' : Actual ss R₀ t ≃ Part L A (R₀ t).N.domain)
    (hj : ∀ x, F (put ss R₀ m s x) = (J x).val)
    (hj' : ∀ y, F (put ss R₀ m t y) = (J' y).val)
    (C : GeometricChart (actualPlots ss R₀ s)) (C' : GeometricChart (actualPlots ss R₀ t))
    (a : C.D.Pts) (a' : C'.D.Pts) (he : (J (C.c a)).val = (J' (C'.c a')).val) :
    ∃ f : Coord C.D.dim → Coord C'.D.dim, f a.val = a'.val ∧
      (∀ᶠ z in 𝓝 a.val, DifferentiableAt ℂ f z) ∧
      ∀ᶠ z in 𝓝 a.val, ∃ (u : C.D.Pts) (u' : C'.D.Pts),
        u.val = z ∧ u'.val = f z ∧ (J (C.c u)).val = (J' (C'.c u')).val :=
  comparison_transition ss R₀ m s t
    (chosen_branch_families A genus L ss χ K σ bg s hf ht)
    hp hp' F J J' hj hj' C C' a a' he

end Relative
end ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts.DifferentialModuli.Comparison.Universal
end
