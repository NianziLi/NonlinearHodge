import NonlinearBKNMorphism.Algebra.LieTheory.CartanCoordinatesReduction
import NonlinearBKNMorphism.Algebra.LieTheory.AnalyticCartanModel
import Batteries.Tactic.OpenPrivate
import Mathlib.Analysis.Calculus.Deriv.Prod

noncomputable section

open Set Filter Topology
open scoped Manifold ContDiff
open NzLean.NonlinearHarmonicMetrics.CentralCompactImaginaryReturn
open NzLean.NonlinearHarmonicMetrics.CartanAdjointWeightFlow
open ComplexFiberBundle.Algebra.LieGroups
open ComplexFiberBundle.Algebra.LieGroups.CartanConjugation

open private regularChart from NonlinearBKNMorphism.Algebra.LieTheory.CartanCoordinatesReduction
open private ExpChart.proper_Ad_one ExpChart.proper_Ad_mul ExpChart.proper_one_mem
  ExpChart.proper_log_one ExpChart.proper_diffAd from NonlinearBKNMorphism.Algebra.LieTheory.CartanProductProperness
open private chartD_compAt holLeft descended_characters character_germ character_derivative
  alongDerivativeAt zero_of_lift lift_fixed fixed_zero
  from NonlinearBKNMorphism.Algebra.LieTheory.CentralCompactImaginaryReturn
open private analyticInCharts from NonlinearBKNMorphism.Algebra.LieTheory.AnalyticCartanModel

namespace ComplexFiberBundle.Geometry.HarmonicMetrics

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {G : Type*} [Group G] [TopologicalSpace G] [ChartedSpace E G]

/-- The coordinate characters raised to the order of the central kernel
are holomorphic even though a lift is only specified at each germ. -/
private theorem quotientCharacterHolomorphic
    {S : Type*} [Group S] [TopologicalSpace S]
    {n r m : ℕ} [ChartedSpace (Vec n) S] {j : Fin r}
    {q : Torus r × S →* G} {Q : Vec r × S → G}
    (hsur : Function.Surjective q)
    (hb : ∀ a : Torus r × S, ∃ p : G → Torus r × S, QuotientBranch E (Vec n) q Q a p)
    {χ : G →* ℂ} (hχ : ∀ x : Torus r × S, χ (q x) = (torusVec x.1 j) ^ m) :
    MDifferentiable 𝓘(ℂ,E) 𝓘(ℂ,ℂ) (fun x => χ x) := by
  intro x
  obtain ⟨a, rfl⟩ := hsur x
  obtain ⟨p, _, ht, _, hr, _⟩ := hb a
  have hd := (mdifferentiableAt_pi_space.mp ht) j
  exact (hd.pow m).congr_of_eventuallyEq (character_germ hχ hr)

variable [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E] [FiniteDimensional ℂ E]
  [T2Space G] [SecondCountableTopology G] [ConnectedSpace G]
  [IsManifold 𝓘(ℂ,E) ∞ G] [IsTopologicalGroup G]

omit [IsScalarTower ℝ ℂ E] [FiniteDimensional ℂ E] [T2Space G] [SecondCountableTopology G]
  [ConnectedSpace G] [IsManifold 𝓘(ℂ,E) ∞ G] in
private theorem adjointHolomorphic (c : ExpChart G E) (hm : HolMul E G)
    (di : ∀ᶠ y in 𝓝 (1 : G), MDifferentiableAt 𝓘(ℂ,E) 𝓘(ℂ,E) c.exp.symm y) :
    MDifferentiable 𝓘(ℂ,E) 𝓘(ℂ,E →L[ℂ] E) c.Ad := by
  let B : E → E →L[ℂ] E := fun X => c.Ad (c.exp X)
  have db : MDifferentiableAt 𝓘(ℂ,E) 𝓘(ℂ,E →L[ℂ] E) B (c.exp.symm 1) := by
    rw [(ExpChart.proper_log_one c)]
    exact mdifferentiableAt_iff_differentiableAt.mpr (ExpChart.proper_diffAd c)
  have d1 : MDifferentiableAt 𝓘(ℂ,E) 𝓘(ℂ,E →L[ℂ] E) c.Ad 1 := by
    apply (db.comp (1 : G) di.self_of_nhds).congr_of_eventuallyEq
    filter_upwards [c.exp.open_target.mem_nhds (ExpChart.proper_one_mem c)] with x hx
    exact congrArg c.Ad (c.exp.right_inv hx).symm
  intro g
  let L := ContinuousLinearMap.compL ℂ E E E (c.Ad g)
  have dL : MDifferentiable 𝓘(ℂ,E →L[ℂ] E) 𝓘(ℂ,E →L[ℂ] E) L :=
    mdifferentiable_iff_differentiable.mpr L.differentiable
  have d2 : MDifferentiableAt 𝓘(ℂ,E) 𝓘(ℂ,E →L[ℂ] E) c.Ad (g⁻¹ * g) := by
    rw [inv_mul_cancel]
    exact d1
  apply ((dL _).comp g (d2.comp g (holLeft hm g⁻¹ g))).congr_of_eventuallyEq
  filter_upwards with x
  ext v
  change c.Ad x v = c.Ad g (c.Ad (g⁻¹ * x) v)
  rw [← (ExpChart.proper_Ad_mul c), mul_inv_cancel_left]

/-- Use the adjoint representation and the characters of the torus factor.
Their direct product has injective infinitesimal action. We do not need the
finite central kernel of the representation to be trivial. -/
theorem reductiveAlgebraDifferential (hG : IsComplexReductive E G) :
    ∃ (r : ℕ) (R : G →* ((E →L[ℂ] E) × Vec r)),
      ContMDiff 𝓘(ℂ,E) 𝓘(ℂ,(E →L[ℂ] E) × Vec r) ∞ (fun g => R g) ∧
      Function.Injective (chartD E ((E →L[ℂ] E) × Vec r) (fun g => R g) 1) := by
  obtain ⟨c,graph,tangent,hol,di⟩ := regularChart hG
  have hcen {Z : E} (h : c.infinitesimal Z = 0) : Z ∈ centralLie E G :=
    (CartanProperness.central_ker c hG graph tangent hol h).1
  have dA := adjointHolomorphic c hG.1 di
  obtain ⟨hm, _, r, n, S, gs, ts, hpres⟩ := hG
  let _ : Group S := gs
  let _ : TopologicalSpace S := ts
  obtain ⟨cs, hS⟩ := hpres
  let _ : ChartedSpace (Vec n) S := cs
  obtain ⟨_, _, _, hmS, _, hss, q, hq⟩ := hS
  obtain ⟨hsur, hfin, _, Q, he, hQ, hb⟩ := hq
  obtain ⟨m, hmp, hchars⟩ := descended_characters q hsur hfin
  choose χ hχ using hchars
  let R : G →* ((E →L[ℂ] E) × Vec r) :=
    { toFun := fun g => (c.Ad g, fun j => χ j g)
      map_one' := by
        refine Prod.ext ?_ (funext fun j => map_one (χ j))
        exact ContinuousLinearMap.ext (ExpChart.proper_Ad_one c)
      map_mul' := fun g h => by
        refine Prod.ext ?_ (funext fun j => map_mul (χ j) g h)
        exact ContinuousLinearMap.ext ((ExpChart.proper_Ad_mul c) g h) }
  have dχ (j : Fin r) := quotientCharacterHolomorphic hsur hb (hχ j)
  have dsnd : MDifferentiable 𝓘(ℂ,E) 𝓘(ℂ,Vec r) (fun g j => χ j g) :=
    mdifferentiable_pi_space_iff.mpr dχ
  have dR : MDifferentiable 𝓘(ℂ,E) 𝓘(ℂ,(E →L[ℂ] E) × Vec r) (fun g => R g) := by
    exact dA.prodMk_space dsnd
  refine ⟨r,R,(analyticInCharts dR).of_le le_top, (injective_iff_map_eq_zero _).mpr ?_⟩
  intro Z hZ
  obtain ⟨u,hu,_⟩ := (graph Z (c.exp Z)).mpr rfl
  have heval : MDifferentiableAt 𝓘(ℂ,E) 𝓘(ℂ,(E →L[ℂ] E) × Vec r)
      (fun g => R g) 1 := dR 1
  have hd := alongDerivativeAt hu heval
  rw [hZ] at hd
  have hz : Z ∈ centralLie E G := by
    have h1 : HasDerivAt (fun z : ℂ => c.Ad (c.exp (z • Z))) 0 0 := by
      have hfst : HasDerivAt (fun z : ℂ => c.Ad (evalLine u z)) 0 0 :=
        (ContinuousLinearMap.fst ℂ (E →L[ℂ] E) (Vec r)).hasFDerivAt.comp_hasDerivAt 0 hd
      apply hfst.congr_of_eventuallyEq
      filter_upwards with z
      rw [CartanProperness.alongLine c graph hu]
    have h2 := c.adjDeriv Z (CartanProperness.expLineAdd c graph Z) 0
    have de := h2.unique h1
    rw [zero_smul,c.exp_zero] at de
    have hi : c.Ad 1 = ContinuousLinearMap.id ℂ E :=
      ContinuousLinearMap.ext (ExpChart.proper_Ad_one c)
    rw [hi,ContinuousLinearMap.id_comp] at de
    exact hcen de
  obtain ⟨p, hbranch⟩ := hb (1 : Torus r × S)
  unfold QuotientBranch at hbranch
  rw [map_one] at hbranch
  obtain ⟨hp, ht, hs, hr, hl⟩ := hbranch
  let t : G → Vec r := fun x => torusVec (p x).1
  let s : G → S := fun x => (p x).2
  have ht1 : t 1 = 1 := by
    change torusVec (p 1).1 = 1
    rw [hp]
    rfl
  have hs0 : chartD E (Vec n) s 1 Z = 0 :=
    fixed_zero hss _ (lift_fixed q Q p he hp ht hs hr hl hm hmS hz)
  have ht0 : chartD E (Vec r) t 1 Z = 0 := by
    funext j
    have hval : (fun x : G => χ j x) =ᶠ[𝓝 (1 : G)] (fun x => (t x j) ^ m) :=
      character_germ (hχ j) hr
    have d := character_derivative ht ht1 hval hu
    have dj : HasDerivAt (fun z : ℂ => χ j (evalLine u z)) 0 0 :=
      (hasDerivAt_pi.mp ((ContinuousLinearMap.snd ℂ (E →L[ℂ] E) (Vec r)).hasFDerivAt.comp_hasDerivAt 0 hd)) j
    exact (mul_eq_zero.mp (d.unique dj)).resolve_left (Nat.cast_ne_zero.mpr hmp.ne')
  have hQ1 : MDifferentiableAt ((𝓘(ℂ,Vec r)).prod (𝓘(ℂ,Vec n)))
      𝓘(ℂ,E) Q (t 1, s 1) := by
    change MDifferentiableAt ((𝓘(ℂ,Vec r)).prod (𝓘(ℂ,Vec n)))
      𝓘(ℂ,E) Q (asPoint (p 1))
    rw [hp]
    exact hQ 1
  have hsec : (Q ∘ (fun x : G => (t x, s x))) =ᶠ[𝓝 (1 : G)] id :=
    hr.mono fun x hx => (he (p x)).trans hx
  exact zero_of_lift Q t s ht hs hQ1 hsec Z ht0 hs0

end ComplexFiberBundle.Geometry.HarmonicMetrics
end