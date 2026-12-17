import ComplexFiberBundle.Geometry.HodgeVariation.SumChartChange
import ComplexFiberBundle.Geometry.HodgeVariation.RadialFamilyChange
import ComplexFiberBundle.Geometry.HodgeVariation.SaturatedComponents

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

variable (ss : SemisimpleGroup G) (R : ∀ s, RadialCoordinates A genus L s)
    (m : Identified ss R) (s t : S)

/-- Local realization of an analytic plot of the smooth quotient of
each bundle type by a family of representatives. -/
def BranchFamilies : Prop :=
  ∀ δ (T : Parameter) (v : T.Pts → radialBranch ss R s δ),
    radialPlots ss R s δ T v → ∀ x : T.Pts,
      ∃ W : Set T.Pts, ∃ hW : IsOpen W, x ∈ W ∧
        radialFamily ss R s δ (paramPart T W hW) (fun y => v (pin T W hW y))

theorem radial_plots_stable (δ : bundleLabels A genus L s ss) :
    ParamStable (radialPlots ss R s δ) :=
  stable_subplots _ _

theorem radial_plots_local (δ : bundleLabels A genus L s ss) :
    Descent.Local (radialPlots ss R s δ) := by
  intro T v h
  exact Saturated.locality
    (Marked.families (ℂ × Coord d) (bundles ss R s δ) (actualCurves R s) (hodgeGroup L) 1 (R s).M) T
    (fun y => Marked.inclusion (ℂ × Coord d) (bundles ss R s δ)
      (actualCurves R s) (hodgeGroup L) 1 (v y)) h

theorem radial_plot_change (hl : BranchFamilies ss R s)
    (δ : bundleLabels A genus L s ss) (δ' : bundleLabels A genus L t ss)
    (T : Parameter) (v : T.Pts → radialBranch ss R s δ) (v' : T.Pts → radialBranch ss R t δ')
    (he : ∀ u, put ss R m s ⟨δ,v u⟩ = put ss R m t ⟨δ',v' u⟩)
    (hv : Saturated (radialPlots ss R s δ) T v) : radialPlots ss R t δ' T v' := by
  have hr : radialPlots ss R s δ T v := (saturate_subplots _ _).mp hv
  apply radial_plots_local ss R t δ' T v'
  intro Q k hk x
  obtain ⟨W,hW,hx,hf⟩ := hl δ Q (v ∘ k)
    (radial_plots_stable ss R s δ T Q v k hr hk) x
  refine ⟨W,hW,hx,?_⟩
  have ha := radial_family_change ss R m s t δ δ' (paramPart Q W hW)
    (fun y => v (k (pin Q W hW y))) (fun y => v' (k (pin Q W hW y)))
    (fun y => he _) hf
  exact Descent.family_map
    (Marked.families_stable (ℂ × Coord d) (bundles ss R t δ') (actualCurves R t)
      (hodgeGroup L) 1 (R t).M) _ _ ha

/-- The transition is holomorphic near each common point and gives
the same global Dolbeault class, including its actual base point. -/
theorem patch_transition (hl : BranchFamilies ss R s)
    (hp : let _ := naturalTopology ss R m
          let _ := familyTopology (actualPlots ss R s)
          Topology.IsOpenEmbedding (put ss R m s))
    (hp' : let _ := naturalTopology ss R m
           let _ := familyTopology (actualPlots ss R t)
           Topology.IsOpenEmbedding (put ss R m t))
    (C : GeometricChart (actualPlots ss R s)) (C' : GeometricChart (actualPlots ss R t))
    (a : C.D.Pts) (a' : C'.D.Pts)
    (he : put ss R m s (C.c a) = put ss R m t (C'.c a')) :
    ∃ F : Coord C.D.dim → Coord C'.D.dim, F a.val = a'.val ∧
      (∀ᶠ z in 𝓝 a.val, DifferentiableAt ℂ F z) ∧
      ∀ᶠ z in 𝓝 a.val, ∃ (u : C.D.Pts) (u' : C'.D.Pts),
        u.val = z ∧ u'.val = F z ∧ put ss R m s (C.c u) = put ss R m t (C'.c u') := by
  let _ := naturalTopology ss R m
  exact sum_chart_change (radial_plots_stable ss R s) (radial_plots_local ss R s)
    (radial_plots_stable ss R t) (put ss R m s) (put ss R m t) hp hp'
    (radial_plot_change ss R m s t hl) C C' a a' he

theorem comparison_transition (hl : BranchFamilies ss R s)
    (hp : let _ := naturalTopology ss R m
          let _ := familyTopology (actualPlots ss R s)
          Topology.IsOpenEmbedding (put ss R m s))
    (hp' : let _ := naturalTopology ss R m
           let _ := familyTopology (actualPlots ss R t)
           Topology.IsOpenEmbedding (put ss R m t))
    (F : Total ss R ≃ DifferentialModuli.SmoothPart L (curveCoordinates A))
    (J : Actual ss R s ≃ Part L A (R s).N.domain)
    (J' : Actual ss R t ≃ Part L A (R t).N.domain)
    (hj : ∀ x, F (put ss R m s x) = (J x).val)
    (hj' : ∀ y, F (put ss R m t y) = (J' y).val)
    (C : GeometricChart (actualPlots ss R s)) (C' : GeometricChart (actualPlots ss R t))
    (a : C.D.Pts) (a' : C'.D.Pts) (he : (J (C.c a)).val = (J' (C'.c a')).val) :
    ∃ f : Coord C.D.dim → Coord C'.D.dim, f a.val = a'.val ∧
      (∀ᶠ z in 𝓝 a.val, DifferentiableAt ℂ f z) ∧
      ∀ᶠ z in 𝓝 a.val, ∃ (u : C.D.Pts) (u' : C'.D.Pts),
        u.val = z ∧ u'.val = f z ∧ (J (C.c u)).val = (J' (C'.c u')).val := by
  obtain ⟨f,hf,hd,hm⟩ := patch_transition ss R m s t hl hp hp' C C' a a'
    (F.injective (by rw [hj,hj',he]))
  refine ⟨f,hf,hd,?_⟩
  filter_upwards [hm] with z hz
  obtain ⟨u,u',hu,hu',he⟩ := hz
  exact ⟨u,u',hu,hu',(hj _).symm.trans ((congrArg F he).trans (hj' _))⟩

end Relative
end ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts.DifferentialModuli.Comparison.Universal
end
