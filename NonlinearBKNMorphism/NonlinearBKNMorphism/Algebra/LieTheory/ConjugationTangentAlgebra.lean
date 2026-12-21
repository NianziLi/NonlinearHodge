import NonlinearBKNMorphism.Algebra.LieTheory.RealFormDifferentialExtension
import Mathlib.Algebra.Lie.Basic
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Group

namespace ComplexFiberBundle.Algebra.LieGroups

noncomputable section

open Filter ChartedSpace IsManifold
open scoped Manifold ContDiff Topology
open NzLean.Algebra.RealFormDifferentialExtension

/- Li–Sheng, arXiv 2602.13838v3, Associated bundles, Definition 2.34.
We use the identity-chart differential of conjugation from
RealFormDifferentialExtension. The diagonal identity for conjugation
and symmetry of the second differential give alternation. Differentiating
equivariance gives the Jacobi identity. -/

section Calculus

variable {E F H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup H] [NormedSpace ℝ H]

lemma evaluationDerivative {f : E → F →L[ℝ] H}
    {D : E →L[ℝ] (F →L[ℝ] H)} {c : E}
    (hf : HasFDerivAt f D c) (u : F) :
    HasFDerivAt (fun t => f t u) ((ContinuousLinearMap.apply ℝ H u).comp D) c :=
  (ContinuousLinearMap.apply ℝ H u).hasFDerivAt.comp c hf

lemma variationOfEvaluation {f : E → F →L[ℝ] H} {g : E → F}
    {D : E →L[ℝ] (F →L[ℝ] H)} {P : E →L[ℝ] F} {c : E}
    (hf : HasFDerivAt f D c) (hg : HasFDerivAt g P c) (v : E) :
    fderiv ℝ (fun t => f t (g t)) c v = D v (g c) + f c (P v) := by
  rw [(hf.clm_apply hg).fderiv] <;> first | rfl | exact add_comm _ _

private lemma affineRestriction {c : E} {f : E × E → E}
    (p : E → E × E) (P : E →L[ℝ] (E × E)) (q : E → E) (Q : E →L[ℝ] E)
    (hp : ∀ z, HasFDerivAt p P z) (hq : ∀ z, HasFDerivAt q Q z)
    (he : f ∘ p =ᶠ[𝓝 c] q)
    (hn : ∀ᶠ z in 𝓝 (p c), DifferentiableAt ℝ f z)
    {D : (E × E) →L[ℝ] ((E × E) →L[ℝ] E)}
    (hd : HasFDerivAt (fderiv ℝ f) D (p c)) (x : E) :
    D (P x) (P x) = 0 := by
  have ha : ∀ᶠ z in 𝓝 c, f ∘ p =ᶠ[𝓝 z] q :=
    eventually_eventually_nhds.mpr he
  have hb : ∀ᶠ z in 𝓝 c, DifferentiableAt ℝ f (p z) :=
    (hp c).continuousAt.eventually hn
  have hc : (fun z => fderiv ℝ f (p z) (P x)) =ᶠ[𝓝 c] (fun _ => Q x) := by
    filter_upwards [ha, hb] with z hz hw
    have h := (hw.hasFDerivAt.comp z (hp z)).unique
      ((hq z).congr_of_eventuallyEq hz)
    exact congrArg (fun T : E →L[ℝ] E => T x) h
  have h0 : HasFDerivAt (fun _ : E => Q x) (0 : E →L[ℝ] E) c := by
    apply hasFDerivAt_const
  have h1 := evaluationDerivative (hd.comp c (hp c)) (P x)
  exact congrArg (fun T : E →L[ℝ] E => T x)
    (h1.unique (h0.congr_of_eventuallyEq hc))

private lemma diagonalMixedDerivative (f : E → E → E) (c : E)
    (B : E →L[ℝ] (E →L[ℝ] E))
    (hf : ContDiffAt ℝ ∞ (Function.uncurry f) (c, c))
    (hb : HasFDerivAt (fun z => fderiv ℝ (f z) c) B c)
    (h₁ : (fun z => f z c) =ᶠ[𝓝 c] (fun _ => c))
    (h₂ : (fun z => f c z) =ᶠ[𝓝 c] (fun z => z))
    (h₃ : (fun z => f z z) =ᶠ[𝓝 c] (fun z => z)) (x : E) :
    B x x = 0 := by
  let F := Function.uncurry f
  let p := (c, c)
  let D := fderiv ℝ (fderiv ℝ F) p
  have hn : ∀ᶠ z in 𝓝 p, DifferentiableAt ℝ F z := by
    have h : ContDiffAt ℝ 1 F p := hf.of_le (by decide)
    have he : ∀ᶠ z in 𝓝 p, ContDiffAt ℝ 1 F z := by
      apply h.eventually <;> decide
    exact he.mono fun _ hz => hz.differentiableAt (by decide)
  have hD : HasFDerivAt (fderiv ℝ F) D p := by
    have hu : ContDiffAt ℝ ∞ (Function.uncurry (fun _ : E × E => F)) (p, p) :=
      hf.comp (p, p) contDiffAt_snd
    have ht : ContDiffAt ℝ 1 (fderiv ℝ F) p :=
      ContDiffAt.fderiv (f := fun _ : E × E => F) (g := fun z => z)
        hu contDiffAt_id (by decide)
    exact (ht.differentiableAt (by decide)).hasFDerivAt
  let I := ContinuousLinearMap.id ℝ E
  let O : E →L[ℝ] E := 0
  have hi (t : E) : HasFDerivAt (fun z : E => z) I t := I.hasFDerivAt
  have hc (a t : E) : HasFDerivAt (fun _ : E => a) O t := by
    apply hasFDerivAt_const
  have hl (t : E) : HasFDerivAt (fun z => (z, c)) (I.prod O) t :=
    (hi t).prodMk (hc c t)
  have hr (t : E) : HasFDerivAt (fun z => (c, z)) (O.prod I) t :=
    (hc c t).prodMk (hi t)
  have ht (t : E) : HasFDerivAt (fun z => (z, z)) (I.prod I) t :=
    (hi t).prodMk (hi t)
  have s₁ : D (x, 0) (x, 0) = 0 :=
    affineRestriction (f := F) (c := c) (fun z => (z, c)) (I.prod O)
      (fun _ => c) O hl (hc c) h₁ hn hD x
  have s₂ : D (0, x) (0, x) = 0 :=
    affineRestriction (f := F) (c := c) (fun z => (c, z)) (O.prod I)
      (fun z => z) I hr hi h₂ hn hD x
  have s₃ : D (x, x) (x, x) = 0 :=
    affineRestriction (f := F) (c := c) (fun z => (z, z)) (I.prod I)
      (fun z => z) I ht hi h₃ hn hD x
  have hs : D (0, x) (x, 0) = D (x, 0) (0, x) :=
    hf.isSymmSndFDerivAt (by
      unfold minSmoothness
      rw [if_pos] <;> first | decide | infer_instance) _ _
  have hz : D (x, 0) (0, x) = 0 := by
    have he : (x, x) = (x, (0 : E)) + (0, x) := by simp
    simp only [he, map_add, ContinuousLinearMap.add_apply,
      s₁, s₂, hs, zero_add, add_zero] at s₃
    have h : (2 : ℝ) • D (x, 0) (0, x) = 0 := by
      rw [two_smul]
      exact s₃
    exact (smul_eq_zero.mp h).resolve_left two_ne_zero
  have hnear : ∀ᶠ z in 𝓝 c, DifferentiableAt ℝ F (z, c) :=
    (hl c).continuousAt.eventually hn
  have he : (fun z => fderiv ℝ (f z) c x) =ᶠ[𝓝 c]
      (fun z => fderiv ℝ F (z, c) (0, x)) := by
    filter_upwards [hnear] with z hz'
    have h := hz'.hasFDerivAt.comp c ((hc z c).prodMk (hi c))
    exact congrArg (fun T : E →L[ℝ] E => T x) h.fderiv
  have hleft : HasFDerivAt (fderiv ℝ F ∘ (fun z : E => (z, c)))
      (D.comp (I.prod O)) c := by
    refine HasFDerivAt.comp c ?_ ?_
    · exact hD
    · exact hl c
  have hd := (evaluationDerivative hb x).unique
    ((evaluationDerivative hleft (0, x)).congr_of_eventuallyEq he)
  exact (congrArg (fun T : E →L[ℝ] E => T x) hd).trans hz

end Calculus

section Group

variable (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
  (G : Type*) [Group G] [TopologicalSpace G] [ChartedSpace E G]
  [LieGroup 𝓘(ℝ, E) ∞ G]

private lemma conjugationGerm (g : G) :
    coordMap E E (conjugateBy g) (unitCoord E G) = unitCoord E G ∧
    HasFDerivAt (coordMap E E (conjugateBy g))
      (fderiv ℝ (coordMap E E (conjugateBy g)) (unitCoord E G)) (unitCoord E G) ∧
    ∀ᶠ z in 𝓝 (unitCoord E G),
      (chartAt E (1 : G)).symm (coordMap E E (conjugateBy g) z) =
        conjugateBy g ((chartAt E (1 : G)).symm z) := by
  let e := chartAt E (1 : G)
  let c := unitCoord E G
  have hs : (1 : G) ∈ e.source := mem_chart_source E 1
  have ht : c ∈ e.target := e.map_source hs
  have he : e.symm c = 1 := e.left_inv hs
  have h1 : conjugateBy g 1 = 1 := by simp [conjugateBy]
  have a : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (fun _ : G => g) := contMDiff_const
  have i : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (fun x : G => x) := contMDiff_id
  have h : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (conjugateBy g) := (a.mul i).mul a.inv
  refine ⟨?_, ?_, ?_⟩
  · change e (conjugateBy g (e.symm c)) = e 1
    rw [he, h1]
  · have h' := h (1 : G)
    rw [contMDiffAt_iff] at h'
    have d := h'.2.contDiffAt (by
      refine Filter.mem_of_superset Filter.univ_mem ?_
      intro z _
      exact ⟨z, rfl⟩)
    change ContDiffAt ℝ ∞ (fun z : E => chartAt E (conjugateBy g 1)
      (conjugateBy g ((chartAt E (1 : G)).symm z))) (unitCoord E G) at d
    rw [h1] at d
    exact (d.differentiableAt (by decide)).hasFDerivAt
  · have hi : ContinuousAt (fun z => conjugateBy g (e.symm z)) c :=
      h.continuous.continuousAt.comp (e.symm.continuousAt ht)
    unfold ContinuousAt at hi
    simp only [he, h1] at hi
    filter_upwards [hi (e.open_source.mem_nhds hs)] with z hz
    exact e.left_inv hz

/-- The differential at the identity of each inner automorphism. -/
def chartAdjoint : G →* (E →L[ℝ] E) where
  toFun g := fderiv ℝ (coordMap E E (conjugateBy g)) (unitCoord E G)
  map_one' := by
    let e := chartAt E (1 : G)
    let c := unitCoord E G
    let I := ContinuousLinearMap.id ℝ E
    have ht : c ∈ e.target := e.map_source (mem_chart_source E 1)
    have he : coordMap E E (conjugateBy (1 : G)) =ᶠ[𝓝 c] ⇑I := by
      filter_upwards [e.open_target.mem_nhds ht] with z hz
      change e (1 * e.symm z * (1 : G)⁻¹) = z
      rw [one_mul, inv_one, mul_one, e.right_inv hz]
    exact (I.hasFDerivAt.congr_of_eventuallyEq he).fderiv
  map_mul' := by
    intro g h
    let e := chartAt E (1 : G)
    let c := unitCoord E G
    obtain ⟨_, hg, _⟩ := conjugationGerm E G g
    obtain ⟨h0, hh, hc⟩ := conjugationGerm E G h
    have hg' : HasFDerivAt (coordMap E E (conjugateBy g))
        (fderiv ℝ (coordMap E E (conjugateBy g)) c)
        (coordMap E E (conjugateBy h) c) := by
      rw [h0]
      exact hg
    have he : coordMap E E (conjugateBy (g * h)) =ᶠ[𝓝 c]
        coordMap E E (conjugateBy g) ∘ coordMap E E (conjugateBy h) := by
      filter_upwards [hc] with z hz
      change e (g * h * e.symm z * (g * h)⁻¹) =
        e (g * e.symm (coordMap E E (conjugateBy h) z) * g⁻¹)
      change e.symm (coordMap E E (conjugateBy h) z) = h * e.symm z * h⁻¹ at hz
      rw [hz]
      apply congrArg e
      group
    exact ((hg'.comp c hh).congr_of_eventuallyEq he).fderiv

private lemma smoothJointConjugation :
    ContDiffAt ℝ ∞ (Function.uncurry (conjugationCoord E G))
      (unitCoord E G, unitCoord E G) := by
  have a : ContMDiff ((𝓘(ℝ, E)).prod (𝓘(ℝ, E))) 𝓘(ℝ, E) ∞
      (fun p : G × G => p.1) := contMDiff_fst
  have b : ContMDiff ((𝓘(ℝ, E)).prod (𝓘(ℝ, E))) 𝓘(ℝ, E) ∞
      (fun p : G × G => p.2) := contMDiff_snd
  have h : ContMDiff ((𝓘(ℝ, E)).prod (𝓘(ℝ, E))) 𝓘(ℝ, E) ∞
      (fun p : G × G => conjugateBy p.1 p.2) := (a.mul b).mul a.inv
  have h0 := h ((1 : G), (1 : G))
  rw [contMDiffAt_iff] at h0
  have d := h0.2.contDiffAt (by
    refine Filter.mem_of_superset Filter.univ_mem ?_
    intro z _
    exact ⟨⟨z.1, z.2⟩, rfl⟩)
  change ContDiffAt ℝ ∞ (fun z : E × E => chartAt E (conjugateBy (1 : G) 1)
    (conjugateBy ((chartAt E (1 : G)).symm z.1)
      ((chartAt E (1 : G)).symm z.2))) (unitCoord E G, unitCoord E G) at d
  rw [show conjugateBy (1 : G) 1 = 1 by simp [conjugateBy]] at d
  exact d

theorem chartAdjointDerivative :
    HasFDerivAt (adjointCoord ℝ E G) (tangentBracket ℝ E G) (unitCoord E G) := by
  have h : ContDiffAt ℝ 1 (adjointCoord ℝ E G) (unitCoord E G) := by
    unfold adjointCoord
    exact ContDiffAt.fderiv (f := conjugationCoord E G)
      (g := fun _ : E => unitCoord E G) (smoothJointConjugation E G)
      contDiffAt_const (by decide)
  exact (h.differentiableAt (by decide)).hasFDerivAt

theorem chartAdjointIdentity : adjointCoord ℝ E G (unitCoord E G) = 1 := by
  let e := chartAt E (1 : G)
  have he : e.symm (unitCoord E G) = 1 := e.left_inv (mem_chart_source E 1)
  change chartAdjoint E G (e.symm (unitCoord E G)) = 1
  rw [he, map_one]

theorem chartAdjointContinuous [IsTopologicalGroup G] :
    Continuous (chartAdjoint E G) := by
  let A := chartAdjoint E G
  let e := chartAt E (1 : G)
  have hs : (1 : G) ∈ e.source := mem_chart_source E 1
  have h1 : ContinuousAt A (1 : G) := by
    have hc : ContinuousAt (adjointCoord ℝ E G) (e 1) :=
      (chartAdjointDerivative E G).continuousAt
    have h := hc.comp (e.continuousAt hs)
    refine h.congr ?_
    filter_upwards [e.open_source.mem_nhds hs] with g hg
    have he : adjointCoord ℝ E G (e g) = A g := by
      change A (e.symm (e g)) = A g
      rw [e.left_inv hg]
    first | exact he | exact he.symm
  apply continuous_iff_continuousAt.mpr
  intro g
  have h0 : ContinuousAt A (g⁻¹ * g) := by rw [inv_mul_cancel]; exact h1
  have h : ContinuousAt (fun z => A g * A (g⁻¹ * z)) g :=
    continuousAt_const.mul (h0.comp (continuousAt_const.mul continuousAt_id))
  have he : (fun z => A g * A (g⁻¹ * z)) = (fun z => A z) := by
    funext z
    rw [← map_mul, ← mul_assoc, mul_inv_cancel, one_mul]
  rw [he] at h
  exact h

private lemma bracketAlternating (x : E) : tangentBracket ℝ E G x x = 0 := by
  let e := chartAt E (1 : G)
  let c := unitCoord E G
  have hs : (1 : G) ∈ e.source := mem_chart_source E 1
  have he : e.symm c = 1 := e.left_inv hs
  have ht : e.target ∈ 𝓝 c := e.open_target.mem_nhds (e.map_source hs)
  refine diagonalMixedDerivative (conjugationCoord E G) c (tangentBracket ℝ E G)
    (smoothJointConjugation E G) (chartAdjointDerivative E G) ?_ ?_ ?_ x
  · refine Filter.Eventually.of_forall fun z => ?_
    change e (e.symm z * e.symm c * (e.symm z)⁻¹) = e 1
    rw [he, mul_one, mul_inv_cancel]
  · filter_upwards [ht] with z hz
    change e (e.symm c * e.symm z * (e.symm c)⁻¹) = z
    rw [he, one_mul, inv_one, mul_one, e.right_inv hz]
  · filter_upwards [ht] with z hz
    change e (e.symm z * e.symm z * (e.symm z)⁻¹) = z
    rw [mul_assoc, mul_inv_cancel, mul_one, e.right_inv hz]

private lemma bracketEquivariant (g : G) (x y : E) :
    chartAdjoint E G g (tangentBracket ℝ E G x y) =
      tangentBracket ℝ E G (chartAdjoint E G g x) (chartAdjoint E G g y) := by
  let A := chartAdjoint E G
  let e := chartAt E (1 : G)
  let c := unitCoord E G
  let M := adjointCoord ℝ E G
  let D := tangentBracket ℝ E G
  let f := coordMap E E (conjugateBy g)
  obtain ⟨h0, hf, hc⟩ := conjugationGerm E G g
  have hm : HasFDerivAt M D c := chartAdjointDerivative E G
  have hm' : HasFDerivAt M D (f c) := by
    change HasFDerivAt M D (coordMap E E (conjugateBy g) (unitCoord E G))
    rw [h0]
    exact hm
  have he : (fun z => A g (M z y)) =ᶠ[𝓝 c]
      (fun z => M (f z) (A g y)) := by
    filter_upwards [hc] with z hz
    have h : e.symm (f z) = g * e.symm z * g⁻¹ := hz
    change (A g * A (e.symm z)) y = (A (e.symm (f z)) * A g) y
    rw [h, ← map_mul, ← map_mul, mul_assoc (g * e.symm z) g⁻¹,
      inv_mul_cancel, mul_one]
  have hl := (A g).hasFDerivAt.comp c (evaluationDerivative hm y)
  have hr := (evaluationDerivative hm' (A g y)).comp c hf
  exact congrArg (fun T : E →L[ℝ] E => T x)
    (hl.unique (hr.congr_of_eventuallyEq he))

private lemma bracketLeibniz (x y z : E) :
    tangentBracket ℝ E G x (tangentBracket ℝ E G y z) =
      tangentBracket ℝ E G (tangentBracket ℝ E G x y) z +
        tangentBracket ℝ E G y (tangentBracket ℝ E G x z) := by
  let c := unitCoord E G
  let M := adjointCoord ℝ E G
  let D := tangentBracket ℝ E G
  have hd : HasFDerivAt M D c := chartAdjointDerivative E G
  have h0 : M c = 1 := chartAdjointIdentity E G
  have he : (fun t => D (M t y) (M t z)) = (fun t => M t (D y z)) := by
    funext t
    exact (bracketEquivariant E G ((chartAt E (1 : G)).symm t) y z).symm
  have h := variationOfEvaluation
    (D.hasFDerivAt.comp c (evaluationDerivative hd y)) (evaluationDerivative hd z) x
  change fderiv ℝ (fun t => D (M t y) (M t z)) c x =
    D (D x y) (M c z) + D (M c y) (D x z) at h
  rw [he, (evaluationDerivative hd (D y z)).fderiv, h0] at h
  exact h

/-- The genuine tangent bracket in the chosen identity chart. -/
abbrev chartLieRing : LieRing E where
  toAddCommGroup := inferInstance
  bracket x y := tangentBracket ℝ E G x y
  add_lie := by
    intro x y z
    exact congrArg (fun T : E →L[ℝ] E => T z) (map_add (tangentBracket ℝ E G) x y)
  lie_add := fun x y z => map_add (tangentBracket ℝ E G x) y z
  lie_self := bracketAlternating E G
  leibniz_lie := bracketLeibniz E G

abbrev chartLieAlgebra : letI := chartLieRing E G; LieAlgebra ℝ E := by
  let modE : Module ℝ E := inferInstance
  letI := chartLieRing E G
  exact { toModule := modE
          lie_smul := fun t x y => map_smul (tangentBracket ℝ E G x) t y }

end Group

end

end ComplexFiberBundle.Algebra.LieGroups
