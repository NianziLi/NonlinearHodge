import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-! # Implicit graphs for the local Hitchin solution slice -/

noncomputable section

open Filter
open scoped Topology ContDiff

namespace NonlinearHodge.PaperGeometry.HitchinSlice

variable {𝕜 : Type*} [RCLike 𝕜]
variable {U N F : Type*}
  [NormedAddCommGroup U] [NormedSpace 𝕜 U] [CompleteSpace U]
  [NormedAddCommGroup N] [NormedSpace 𝕜 N] [CompleteSpace N]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- The regular equation in the complement of the harmonic tangent
space has a unique local graph. Its correction has vanishing first
derivative in the harmonic directions. -/
theorem exists_implicit_graph {n : WithTop ℕ∞} (hn : 1 ≤ n)
    (residual : U × N → F) (e : N ≃L[𝕜] F) (atZero : residual (0,0) = 0)
    (smooth : ContDiffAt 𝕜 n residual (0,0))
    (derivative : HasFDerivAt residual
      (e.toContinuousLinearMap.comp (ContinuousLinearMap.snd 𝕜 U N)) (0,0)) :
    ∃ correction : U → N, correction 0 = 0 ∧ ContDiffAt 𝕜 n correction 0 ∧
      HasFDerivAt correction (0 : U →L[𝕜] N) 0 ∧
      (∀ᶠ u in 𝓝 (0 : U), residual (u,correction u) = 0) ∧
      ∀ᶠ p in 𝓝 ((0,0) : U × N), residual p = 0 ↔ p.2 = correction p.1 := by
  let P : U × N → U × F := fun p => (p.1,residual p)
  let L : (U × N) ≃L[𝕜] U × F := (ContinuousLinearEquiv.refl 𝕜 U).prodCongr e
  have origin : P (0,0) = (0,0) := Prod.ext rfl atZero
  have hP : ContDiffAt 𝕜 n P (0,0) := contDiffAt_fst.prodMk smooth
  have dP : HasFDerivAt P L.toContinuousLinearMap (0,0) := by
    have fstD : HasFDerivAt Prod.fst (ContinuousLinearMap.fst 𝕜 U N) (0,0) := hasFDerivAt_fst
    exact fstD.prodMk derivative
  have hn0 := ENat.one_le_iff_ne_zero_withTop.mp hn
  have strict := hP.hasStrictFDerivAt dP hn0
  let inverse := hP.localInverse dP hn0
  let correction : U → N := fun u => (inverse (u,0)).2
  have inverseOrigin : inverse (0,0) = (0,0) := by
    rw [← origin]
    exact hP.localInverse_apply_image dP hn0
  have invSmooth : ContDiffAt 𝕜 n inverse (0,0) := by
    rw [← origin]
    exact hP.to_localInverse dP hn0
  have invDeriv : HasFDerivAt inverse L.symm.toContinuousLinearMap (0,0) := by
    rw [← origin]
    exact strict.to_localInverse.hasFDerivAt
  have inclusion : ContDiffAt 𝕜 n (fun u : U => (u,(0 : F))) 0 :=
    contDiffAt_id.prodMk contDiffAt_const
  have hd := (invDeriv.comp (f := fun u : U => (u,(0 : F))) 0
    ((hasFDerivAt_id (𝕜 := 𝕜) (0 : U)).prodMk (hasFDerivAt_const (0 : F) (0 : U)))).snd
  have dCorrection : HasFDerivAt correction (0 : U →L[𝕜] N) 0 := by
    convert! hd using 1
    ext u
    simp [L, ContinuousLinearEquiv.prodCongr_symm]
  have right : ∀ᶠ u in 𝓝 (0 : U), P (inverse (u,0)) = (u,0) := by
    have near : Tendsto (fun u : U => (u,(0 : F))) (𝓝 0) (𝓝 (0,0)) :=
      continuousAt_id.prodMk continuousAt_const
    have h : ∀ᶠ p in 𝓝 ((0,0) : U × F), P (inverse p) = p := by
      rw [← origin]
      exact strict.eventually_right_inverse
    exact near.eventually h
  have solved : ∀ᶠ u in 𝓝 (0 : U), residual (u,correction u) = 0 := by
    filter_upwards [right] with u h
    have h₁ : (inverse (u,0)).1 = u := congrArg Prod.fst h
    have h₂ : residual (inverse (u,0)) = 0 := congrArg Prod.snd h
    change residual (u,(inverse (u,0)).2) = 0
    have point : (u,(inverse (u,0)).2) = inverse (u,0) := Prod.ext h₁.symm rfl
    exact (congrArg residual point).trans h₂
  refine ⟨correction, congrArg Prod.snd inverseOrigin, (invSmooth.comp (f := fun u : U => (u,(0 : F))) 0 inclusion).snd,
    dCorrection, solved, ?_⟩
  have near : Tendsto (fun p : U × N => p.1) (𝓝 (0,0)) (𝓝 0) := continuousAt_fst
  filter_upwards [strict.eventually_left_inverse, near.eventually solved] with p left hp
  constructor
  · intro h
    have x : P p = (p.1,0) := Prod.ext rfl h
    have h' : inverse (p.1,0) = p := x ▸ left
    exact (congrArg Prod.snd h').symm
  · intro h
    rw [← h] at hp
    simpa only [Prod.eta] using hp

section SolutionProduct

variable {G E : Type*}
  [NormedAddCommGroup G] [NormedSpace 𝕜 G] [CompleteSpace G]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- The germ of the product of a gauge chart with the solution slice.
The inverse coordinates are defined on an ambient neighborhood. -/
structure SolutionProduct (n : WithTop ℕ∞) (act : G × E → E) (solution : E → Prop)
    (x : E) (tangent : U →L[𝕜] E) where
  coordinates : E → G × U
  sectionMap : U → E
  coordinates_at : coordinates x = 0
  section_at : sectionMap 0 = x
  coordinates_smooth : ContDiffAt 𝕜 n coordinates x
  section_smooth : ContDiffAt 𝕜 n sectionMap 0
  section_derivative : HasFDerivAt sectionMap tangent 0
  covers : ∀ᶠ z in 𝓝 x, solution z → act ((coordinates z).1,sectionMap (coordinates z).2) = z
  parametrizes : ∀ᶠ p in 𝓝 ((0,0) : G × U),
    solution (act (p.1,sectionMap p.2)) ∧ coordinates (act (p.1,sectionMap p.2)) = p

variable {n : WithTop ℕ∞}

omit [NormedSpace 𝕜 F] in
/-- Restrict an ambient gauge chart to an implicit solution graph.
The section is built from the supplied correction. -/
theorem exists_solution_product_of_graph (hn : 1 ≤ n)
    (act : G × E → E) (preSlice : U × N → E) (solution : E → Prop)
    (residual : U × N → F) (correction : U → N)
    (origin : correction 0 = 0) (correctionSmooth : ContDiffAt 𝕜 n correction 0)
    (dCorrection : HasFDerivAt correction (0 : U →L[𝕜] N) 0)
    (solved : ∀ᶠ u in 𝓝 (0 : U), residual (u,correction u) = 0)
    (graph : ∀ᶠ p in 𝓝 ((0,0) : U × N), residual p = 0 ↔ p.2 = correction p.1)
    (L : (G × (U × N)) ≃L[𝕜] E)
    (chart_smooth : ContDiffAt 𝕜 n (fun p : G × (U × N) => act (p.1,preSlice p.2)) 0)
    (chart_derivative : HasFDerivAt (fun p => act (p.1,preSlice p.2)) L.toContinuousLinearMap 0)
    (equation : ∀ᶠ p : G × (U × N) in 𝓝 0, solution (act (p.1,preSlice p.2)) ↔ residual p.2 = 0)
    (identity : ∀ᶠ p : U × N in 𝓝 0, act (0,preSlice p) = preSlice p) :
    ∃ P : SolutionProduct n act solution (preSlice (0,0))
      (L.toContinuousLinearMap.comp ((ContinuousLinearMap.inr 𝕜 G (U × N)).comp
        (ContinuousLinearMap.inl 𝕜 U N))), P.sectionMap = fun u => preSlice (u,correction u) := by
  let chart : G × (U × N) → E := fun p => act (p.1,preSlice p.2)
  let x : E := preSlice (0,0)
  have chartBase : chart 0 = x := identity.self_of_nhds
  have hn0 := ENat.one_le_iff_ne_zero_withTop.mp hn
  let inverse := chart_smooth.localInverse chart_derivative hn0
  have strict := chart_smooth.hasStrictFDerivAt chart_derivative hn0
  have inverseBase : inverse x = 0 := by
    rw [← chartBase]
    exact chart_smooth.localInverse_apply_image chart_derivative hn0
  have inverseSmooth : ContDiffAt 𝕜 n inverse x := by
    rw [← chartBase]
    exact chart_smooth.to_localInverse chart_derivative hn0
  have inverseNear : Tendsto inverse (𝓝 x) (𝓝 0) := by
    simpa only [ContinuousAt, inverseBase] using inverseSmooth.continuousAt
  let coordinates : E → G × U := fun z => ((inverse z).1,(inverse z).2.1)
  let sectionMap : U → E := fun u => preSlice (u,correction u)
  let graphMap : G × U → G × (U × N) := fun p => (p.1,(p.2,correction p.2))
  have graphMapNear : Tendsto graphMap (𝓝 0) (𝓝 0) := by
    have sd : ContinuousAt (Prod.snd : G × U → U) 0 := continuousAt_snd
    have corrected : ContinuousAt (fun p : G × U => correction p.2) 0 :=
      correctionSmooth.continuousAt.comp (f := Prod.snd) sd
    have h : ContinuousAt graphMap 0 := continuousAt_fst.prodMk (sd.prodMk corrected)
    have base : graphMap 0 = 0 := by simp [graphMap, origin]
    simpa only [ContinuousAt, base] using h
  let insert : U → G × (U × N) := fun u => (0,(u,correction u))
  have insertBase : insert 0 = 0 := by simp [insert, origin]
  have insertSmooth : ContDiffAt 𝕜 n insert 0 :=
    contDiffAt_const.prodMk (contDiffAt_id.prodMk correctionSmooth)
  have insertD : HasFDerivAt insert
      ((ContinuousLinearMap.inr 𝕜 G (U × N)).comp (ContinuousLinearMap.inl 𝕜 U N)) 0 :=
    (hasFDerivAt_const (0 : G) (0 : U)).prodMk
      ((hasFDerivAt_id (𝕜 := 𝕜) (0 : U)).prodMk dCorrection)
  have chartSection : sectionMap =ᶠ[𝓝 (0 : U)] chart ∘ insert := by
    have T : Tendsto (fun u : U => (u,correction u)) (𝓝 0) (𝓝 0) := by
      have h := continuousAt_id.prodMk correctionSmooth.continuousAt
      simpa only [ContinuousAt, id_eq, origin, Prod.zero_eq_mk] using h
    exact (T.eventually identity).mono fun u h => h.symm
  have sectionSmooth : ContDiffAt 𝕜 n sectionMap 0 := by
    have chartAt : ContDiffAt 𝕜 n chart (insert 0) := by rw [insertBase]; exact chart_smooth
    exact (chartAt.comp 0 insertSmooth).congr_of_eventuallyEq chartSection
  have sectionD : HasFDerivAt sectionMap
      (L.toContinuousLinearMap.comp ((ContinuousLinearMap.inr 𝕜 G (U × N)).comp
        (ContinuousLinearMap.inl 𝕜 U N))) 0 := by
    have chartAt : HasFDerivAt chart L.toContinuousLinearMap (insert 0) := by
      rw [insertBase]
      exact chart_derivative
    exact (chartAt.comp 0 insertD).congr_of_eventuallyEq chartSection
  refine ⟨{ coordinates := coordinates
            sectionMap := sectionMap
            coordinates_at := by
              change coordinates x = 0
              simp [coordinates, inverseBase]
            section_at := by simp [sectionMap, origin, x]
            coordinates_smooth := inverseSmooth.fst.prodMk inverseSmooth.snd.fst
            section_smooth := sectionSmooth
            section_derivative := sectionD
            covers := ?_
            parametrizes := ?_ },rfl⟩
  · have eqRight : ∀ᶠ z in 𝓝 x, chart (inverse z) = z := by
      rw [← chartBase]
      exact strict.eventually_right_inverse
    have sndNear : Tendsto (fun z => (inverse z).2) (𝓝 x) (𝓝 0) :=
      continuous_snd.tendsto 0 |>.comp inverseNear
    filter_upwards [eqRight, inverseNear.eventually equation, sndNear.eventually graph]
      with z iz he hg
    intro hz
    have hsol : solution (chart (inverse z)) := by rw [iz]; exact hz
    have residualZero : residual (inverse z).2 = 0 := he.1 hsol
    have agrees := hg.1 residualZero
    have replace : graphMap (coordinates z) = inverse z := by
      apply Prod.ext
      · rfl
      · apply Prod.ext
        · rfl
        · exact agrees.symm
    change chart (graphMap (coordinates z)) = z
    rw [replace, iz]
  · have sndNear : Tendsto (fun p : G × U => p.2) (𝓝 0) (𝓝 0) := continuous_snd.tendsto 0
    filter_upwards [graphMapNear.eventually strict.eventually_left_inverse,
      graphMapNear.eventually equation, sndNear.eventually solved] with p inverseEq he hz
    refine ⟨he.2 hz, ?_⟩
    change ((inverse (chart (graphMap p))).1,(inverse (chart (graphMap p))).2.1) = p
    change inverse (chart (graphMap p)) = graphMap p at inverseEq
    rw [inverseEq]


/-- In the Hodge decomposition of the ambient configuration coordinates,
solve the transverse equation and restrict the ambient gauge chart to
its local graph. The derivative of the slice is the harmonic inclusion. -/
theorem exists_solution_product (hn : 1 ≤ n)
    (act : G × E → E) (preSlice : U × N → E) (solution : E → Prop)
    (residual : U × N → F) (e : N ≃L[𝕜] F)
    (atZero : residual (0,0) = 0) (residual_smooth : ContDiffAt 𝕜 n residual (0,0))
    (residual_derivative : HasFDerivAt residual
      (e.toContinuousLinearMap.comp (ContinuousLinearMap.snd 𝕜 U N)) (0,0))
    (L : (G × (U × N)) ≃L[𝕜] E)
    (chart_smooth : ContDiffAt 𝕜 n (fun p : G × (U × N) => act (p.1,preSlice p.2)) 0)
    (chart_derivative : HasFDerivAt (fun p => act (p.1,preSlice p.2)) L.toContinuousLinearMap 0)
    (equation : ∀ᶠ p : G × (U × N) in 𝓝 0, solution (act (p.1,preSlice p.2)) ↔ residual p.2 = 0)
    (identity : ∀ᶠ p : U × N in 𝓝 0, act (0,preSlice p) = preSlice p) :
    Nonempty (SolutionProduct n act solution (preSlice (0,0))
      (L.toContinuousLinearMap.comp ((ContinuousLinearMap.inr 𝕜 G (U × N)).comp
        (ContinuousLinearMap.inl 𝕜 U N)))) := by
  obtain ⟨correction, origin, correctionSmooth, dCorrection, solved, graph⟩ :=
    exists_implicit_graph hn residual e atZero residual_smooth residual_derivative
  obtain ⟨product,_⟩ := exists_solution_product_of_graph hn act preSlice solution residual correction origin
    correctionSmooth dCorrection solved graph L chart_smooth chart_derivative equation identity
  exact ⟨product⟩


variable {W : Type*} [NormedAddCommGroup W] [NormedSpace 𝕜 W]

omit [CompleteSpace U] [CompleteSpace G] in
/-- Two solution families with the same slice coordinate differ by a
smooth local gauge parameter. The gauge is computed from the two
inverse coordinates of the local product. -/
theorem SolutionProduct.exists_compensating_gauge
    {act : G × E → E} {solution : E → Prop} {x : E} {tangent : U →L[𝕜] E}
    (P : SolutionProduct n act solution x tangent)
    (difference : G × G → G) (difference_smooth : ContDiffAt 𝕜 n difference (0,0))
    (difference_zero : difference (0,0) = 0)
    (action_law : ∀ g h z, act (difference (g,h), act (h,z)) = act (g,z))
    (left right : W → E) (w₀ : W) (left_at : left w₀ = x) (right_at : right w₀ = x)
    (left_smooth : ContDiffAt 𝕜 n left w₀) (right_smooth : ContDiffAt 𝕜 n right w₀)
    (left_solved : ∀ᶠ w in 𝓝 w₀, solution (left w))
    (right_solved : ∀ᶠ w in 𝓝 w₀, solution (right w))
    (same_label : (fun w => (P.coordinates (left w)).2) =ᶠ[𝓝 w₀]
      fun w => (P.coordinates (right w)).2) :
    ∃ compensator : W → G, compensator w₀ = 0 ∧ ContDiffAt 𝕜 n compensator w₀ ∧
      left =ᶠ[𝓝 w₀] fun w => act (compensator w,right w) := by
  let gauges : W → G × G := fun w => ((P.coordinates (left w)).1,(P.coordinates (right w)).1)
  have gauges_at : gauges w₀ = (0,0) := by simp [gauges, left_at, right_at, P.coordinates_at]
  have fst_diff : ContDiffAt 𝕜 n (fun z => (P.coordinates z).1) x := P.coordinates_smooth.fst
  have smooth_left : ContDiffAt 𝕜 n (fun w => (P.coordinates (left w)).1) w₀ :=
    (left_at ▸ fst_diff : ContDiffAt 𝕜 n (fun z => (P.coordinates z).1) (left w₀)).comp w₀ left_smooth
  have smooth_right : ContDiffAt 𝕜 n (fun w => (P.coordinates (right w)).1) w₀ :=
    (right_at ▸ fst_diff : ContDiffAt 𝕜 n (fun z => (P.coordinates z).1) (right w₀)).comp w₀ right_smooth
  have diff_at : ContDiffAt 𝕜 n difference (gauges w₀) := by rw [gauges_at]; exact difference_smooth
  have left_near : Tendsto left (𝓝 w₀) (𝓝 x) := by
    simpa only [ContinuousAt, left_at] using left_smooth.continuousAt
  have right_near : Tendsto right (𝓝 w₀) (𝓝 x) := by
    simpa only [ContinuousAt, right_at] using right_smooth.continuousAt
  refine ⟨difference ∘ gauges, ?_, diff_at.comp w₀ (smooth_left.prodMk smooth_right), ?_⟩
  · change difference (gauges w₀) = 0
    rw [gauges_at, difference_zero]
  · filter_upwards [left_near.eventually P.covers, right_near.eventually P.covers,
      left_solved, right_solved, same_label] with w hl hr sl sr eq
    have left_form := hl sl
    have right_form := hr sr
    change left w = act (difference (gauges w), right w)
    rw [← left_form, ← right_form]
    change act ((P.coordinates (left w)).1, P.sectionMap (P.coordinates (left w)).2) =
      act (difference ((P.coordinates (left w)).1,(P.coordinates (right w)).1),
        act ((P.coordinates (right w)).1, P.sectionMap (P.coordinates (right w)).2))
    rw [action_law]
    exact congrArg (fun u => act ((P.coordinates (left w)).1,P.sectionMap u)) eq


omit [CompleteSpace U] [CompleteSpace G] in
/-- Build the two-variable gauge comparison used to differentiate a
rotated solution family. A fixed gauge may first align the base points
of the two families. The derivative of the varying gauge is an orbit
tangent. -/
theorem SolutionProduct.exists_gauge_comparison
    {act : G × E → E} {solution : E → Prop} {x : E} {tangent : U →L[𝕜] E}
    (P : SolutionProduct (𝕜 := 𝕜) 2 act solution x tangent)
    (act_smooth : ContDiffAt 𝕜 2 act (0,x))
    (difference : G × G → G) (difference_smooth : ContDiffAt 𝕜 2 difference (0,0))
    (difference_zero : difference (0,0) = 0)
    (action_law : ∀ g h z, act (difference (g,h), act (h,z)) = act (g,z))
    (left right : W → E) (align : E → E) (w₀ : W)
    (left_at : left w₀ = x) (right_at : (align ∘ right) w₀ = x)
    (left_smooth : ContDiffAt 𝕜 2 left w₀) (right_smooth : ContDiffAt 𝕜 2 (align ∘ right) w₀)
    (align_smooth : ContDiffAt 𝕜 2 align (right w₀))
    (left_solved : ∀ᶠ w in 𝓝 w₀, solution (left w))
    (right_solved : ∀ᶠ w in 𝓝 w₀, solution ((align ∘ right) w))
    (same_label : (fun w => (P.coordinates (left w)).2) =ᶠ[𝓝 w₀]
      fun w => (P.coordinates ((align ∘ right) w)).2)
    (orbit : Submodule 𝕜 E) (act_orbit : ∀ a, fderiv 𝕜 act (0,x) (a,0) ∈ orbit) :
    ∃ compare : W × E → E, ContDiffAt 𝕜 2 compare (w₀,right w₀) ∧
      (left =ᶠ[𝓝 w₀] fun w => compare (w,right w)) ∧
      (∀ v, fderiv 𝕜 compare (w₀,right w₀) (0,v) =
        fderiv 𝕜 act (0,x) (0,fderiv 𝕜 align (right w₀) v)) ∧
      ∀ v, fderiv 𝕜 compare (w₀,right w₀) (v,0) ∈ orbit := by
  obtain ⟨gauge, base, smooth, comparison⟩ := P.exists_compensating_gauge difference
    difference_smooth difference_zero action_law left (align ∘ right) w₀ left_at right_at
    left_smooth right_smooth left_solved right_solved same_label
  let args : W × E → G × E := fun p => (gauge p.1,align p.2)
  let p₀ := (w₀,right w₀)
  have args_at : args p₀ = (0,x) := Prod.ext base right_at
  have args_smooth : ContDiffAt 𝕜 2 args p₀ := by
    have first := smooth.comp (f := (Prod.fst : W × E → W)) p₀ contDiffAt_fst
    have second := align_smooth.comp (f := (Prod.snd : W × E → E)) p₀ contDiffAt_snd
    exact first.prodMk second
  have act_at : ContDiffAt 𝕜 2 act (args p₀) := by rw [args_at]; exact act_smooth
  have gaugeD : HasFDerivAt gauge (fderiv 𝕜 gauge w₀) w₀ :=
    (smooth.differentiableAt (by norm_num)).hasFDerivAt
  have alignD : HasFDerivAt align (fderiv 𝕜 align (right w₀)) (right w₀) :=
    (align_smooth.differentiableAt (by norm_num)).hasFDerivAt
  have fstD : HasFDerivAt Prod.fst (ContinuousLinearMap.fst 𝕜 W E) p₀ := hasFDerivAt_fst
  have sndD : HasFDerivAt Prod.snd (ContinuousLinearMap.snd 𝕜 W E) p₀ := hasFDerivAt_snd
  have argsD := (gaugeD.comp p₀ fstD).prodMk (alignD.comp p₀ sndD)
  have comparisonD := ((act_at.differentiableAt (by norm_num)).hasFDerivAt.comp p₀ argsD).fderiv
  refine ⟨act ∘ args, act_at.comp p₀ args_smooth, comparison, ?_, ?_⟩
  · intro v
    change fderiv 𝕜 (act ∘ args) p₀ (0,v) = _
    rw [comparisonD, args_at]
    simp
  · intro v
    change fderiv 𝕜 (act ∘ args) p₀ (v,0) ∈ orbit
    rw [comparisonD, args_at]
    simpa using act_orbit (fderiv 𝕜 gauge w₀ v)

end SolutionProduct

end NonlinearHodge.PaperGeometry.HitchinSlice
