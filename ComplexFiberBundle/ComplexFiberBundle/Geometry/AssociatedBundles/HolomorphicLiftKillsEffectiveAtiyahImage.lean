import ComplexFiberBundle.Geometry.AssociatedBundles.AssociatedAtiyahClass
import ComplexFiberBundle.Geometry.AssociatedBundles.VerticalFieldDolbeaultComparison

/-!
Li–Sheng, Extension classes, proof of Corollary 3.8, line 1246.
We prove the vanishing of the effective Atiyah class image using Theorem 2.37.
The effective principal presentation and the identification of its field
coefficients with the original vertical direct image come from the vertical
field Dolbeault comparison. The subsequent reductive splitting argument
belongs to the corollary.
-/

noncomputable section

open Filter
open scoped Topology Manifold
open NonlinearHodge.PaperGeometry
open NonlinearHodge.PaperGeometry.FlatCharts
open NzLean.ComplexGeometry.AssociatedBundle
open NzLean.ComplexGeometry.Theorem237

set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6
set_option maxHeartbeats 2700000

namespace ComplexFiberBundle.Geometry.AssociatedBundles.VerticalFields

universe u

/-- Restriction to constant fiber plots gives holomorphic scalar evaluations.
Finite dimensionality makes these evaluations generate the full dual. -/
private theorem holomorphicFieldTest {S Y : ComplexManifold.{u}}
    (d : FiniteDimensional ℂ (HField Y))
    (a : S.model → HField Y) (x : S.model)
    (ha : JointHol S Y (fun z => (a z).val) x)
    (L : Module.Dual ℂ (HField Y)) :
    DifferentiableAt ℂ (fun z => L (a z)) x := by
  let V : Submodule ℂ (Module.Dual ℂ (HField Y)) :=
    { carrier := {l | DifferentiableAt ℂ (fun z => l (a z)) x}
      zero_mem' := by
        change DifferentiableAt ℂ (fun _ : S.model => (0 : ℂ)) x
        apply differentiableAt_const
      add_mem' := by
        intro l m hl hm
        change DifferentiableAt ℂ (fun z => l (a z)) x at hl
        change DifferentiableAt ℂ (fun z => m (a z)) x at hm
        exact hl.add hm
      smul_mem' := by
        intro c l hl
        change DifferentiableAt ℂ (fun z => l (a z)) x at hl
        have hc : DifferentiableAt ℂ (fun _ : S.model => c) x := by
          apply differentiableAt_const
        exact hc.mul hl }
  refine all_tests (Y := Y) d V ?_ L
  intro y l
  have hp : Plot Y (fun _ => y) (0 : Y.model) :=
    Eventually.of_forall fun _ => mdifferentiableAt_const
  have he := ha (fun _ => y) 0 hp _ (encode_near Y y)
  have hc : DifferentiableAt ℂ (fun _ : S.model => (0 : Y.model)) x := by
    apply differentiableAt_const
  have hj : DifferentiableAt ℂ (fun z : S.model => (z, (0 : Y.model))) x :=
    differentiableAt_id.prodMk hc
  have hpoint := he.comp x hj
  exact l.toContinuousLinearMap.differentiableAt.comp x hpoint

/-- The antiholomorphic part of a complex-linear differential vanishes,
with the exterior-product convention used in the mixed curvature formula. -/
private theorem mixedDerivativeVanishes {E : Type u}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E]
    [IsScalarTower ℝ ℂ E] {f : E → ℂ} {x : E}
    (hf : DifferentiableAt ℂ f x) (w : E) : mixedDeriv f x w = 0 := by
  have hi : fderiv ℝ f x (Complex.I • w) =
      Complex.I * fderiv ℝ f x w := by
    rw [(hf.hasFDerivAt.restrictScalars ℝ).fderiv]
    change fderiv ℂ f x (Complex.I • w) = Complex.I * fderiv ℂ f x w
    rw [map_smul, smul_eq_mul]
  unfold mixedDeriv
  rw [hi, antiPart_formula, ← mul_assoc, Complex.I_mul_I]
  simp

section

variable {R S G : ComplexManifold.{u}} [Group G.carrier]
  [NormedSpace ℝ S.model] [IsScalarTower ℝ ℂ S.model]

/-- The zero mixed form, including its local primitives and closedness.
Its quotient class is the origin of the Dolbeault model of Theorem 2.37. -/
def zeroMixedRepresentative {V : Type u} [AddCommGroup V] [Module ℂ V]
    (P : PrincipalGeometry R S G) (A : Coefficients G V) :
    GlobalMixed P A := by
  refine ⟨0, ?_, ?_⟩
  · intro s
    obtain ⟨a, ha, he⟩ := global_refl P A 0
    refine ⟨a, Eventually.of_forall ha, ?_⟩
    simpa only [sub_self] using he s
  · intro k p x hk hp v L
    refine ⟨?_, ?_⟩
    · intro w
      change ContDiffAt ℝ _ (fun _ : S.model => (0 : ℂ)) x
      apply contDiffAt_const
    · intro w r
      change mixedDeriv (fun _ : S.model => (0 : ℂ)) x r =
        mixedDeriv (fun _ : S.model => (0 : ℂ)) x w
      have hc : DifferentiableAt ℂ (fun _ : S.model => (0 : ℂ)) x := by
        apply differentiableAt_const
      exact (mixedDerivativeVanishes hc r).trans
        (mixedDerivativeVanishes hc w).symm

/-- A mixed form vanishing on the actual chart domains represents zero.
Values of its coordinate table outside those domains are immaterial. -/
private theorem classOfVanishingForm {V : Type u} [AddCommGroup V] [Module ℂ V]
    (P : PrincipalGeometry R S G) (A : Coefficients G V)
    (F : GlobalMixed P A)
    (van : ∀ (k : S.carrier) (p : S.model → S.carrier) (x : S.model),
      p x ∈ (baseCover P).U k → Plot S p x →
      ∀ v w L, F.val k p x v w L = 0) :
    class11 F = class11 (zeroMixedRepresentative P A) := by
  apply (class11_eq_iff _ _).mpr
  obtain ⟨a, ha, he⟩ := global_refl P A 0
  refine ⟨a, ha, ?_⟩
  intro s
  refine equal11_trans (he s) ?_
  intro k hk p x e hp v w L
  subst s
  change (0 : ℂ) - 0 = F.val k p x v w L - 0
  rw [van k p x hk hp v w L]

variable {Y : ComplexManifold.{u}} [MulAction G.carrier Y.carrier]
  [NormedSpace ℝ Y.model] [IsScalarTower ℝ ℂ Y.model]
  {P : PrincipalGeometry R S G}

/-- Holomorphy of a horizontal splitting in associated product charts.
The underlying relative connection supplies the smooth pure splitting and
its change-of-chart law. The pulled vertical coefficient evaluates the lift
on the differential of a base plot. Joint holomorphy tests both variables. -/
def HolomorphicInProductCharts (D : RelativeConnection P Y) : Prop :=
  ∀ (k : S.carrier) (p : S.model → S.carrier) (x : S.model),
    p x ∈ (baseCover P).U k → Plot S p x →
    ∀ v : S.model,
      JointHol S Y (fun z => (pulled (gamma D) k p v z).val) x

/-- Compute the mixed curvature of the holomorphic lift and use the
negative-sign comparison of Theorem 2.37 in field coefficients. -/
private theorem fieldImageVanishes (h : HolomorphicAction G Y)
    (d : FiniteDimensional ℂ (HField Y))
    (D : RelativeConnection P Y) (hol : HolomorphicInProductCharts D) :
    tau11 P h (dolbeault P (adCoeff P) (atiyahClass P)) =
      class11 (zeroMixedRepresentative P (fieldCoeff h)) := by
  have curv : curvatureClass P h d D =
      class11 (zeroMixedRepresentative P (fieldCoeff h)) := by
    refine classOfVanishingForm P (fieldCoeff h) (curvatureForm P h d D) ?_
    intro k p x hk hp v w L
    have hL := holomorphicFieldTest (S := S) (Y := Y) d
      (pulled (gamma D) k p v) x (hol k p x hk hp v) L
    exact mixedDerivativeVanishes hL w
  have comparison :=
    (associatedCurvatureClass_eq_neg_tau_atiyah P Y h d D).1
  have hn := congrArg (negative11 P (fieldCoeff h)) (comparison.symm.trans curv)
  rw [negative_twice] at hn
  have hz : opposite (zeroMixedRepresentative P (fieldCoeff h)) =
      zeroMixedRepresentative P (fieldCoeff h) := by
    apply Subtype.ext
    exact neg_zero
  exact hn.trans (congrArg (fun F : GlobalMixed P (fieldCoeff h) => class11 F) hz)

/-- Equal fiber transitions on open overlaps have equal manifold
 differential there. The same horizontal graphs therefore glue in the
 projected principal atlas, retaining their joint holomorphy. -/
private theorem transportHolomorphicLift
    {T K : ComplexManifold.{u}} [Group K.carrier] [MulAction K.carrier Y.carrier]
    (Q : PrincipalGeometry T S K)
    (domains : (baseCover Q).U = (baseCover P).U)
    (tr : ∀ i j s, s ∈ (baseCover P).U i → s ∈ (baseCover P).U j →
      ∀ y : Y.carrier, transG Q i j s • y = transG P i j s • y)
    (D : RelativeConnection P Y) (hol : HolomorphicInProductCharts D) :
    ∃ DQ : RelativeConnection Q Y, HolomorphicInProductCharts DQ := by
  let DQ : RelativeConnection Q Y :=
    { horizontal := D.horizontal
      smooth := by
        intro k s hk p x ex hp v
        rw [domains] at hk
        exact D.smooth k s hk p x ex hp v
      change := by
        intro k l s hk hl v y
        rw [domains] at hk hl
        rw [tr k l s hk hl y]
        refine (D.change k l s hk hl v y).trans ?_
        have overlap : ∀ᶠ t in 𝓝 s, ∀ b : Y.carrier,
            transG Q k l t • b = transG P k l t • b := by
          filter_upwards [((baseCover P).op k).mem_nhds hk,
            ((baseCover P).op l).mem_nhds hl] with t ht hu
          exact tr k l t ht hu
        have fst : Tendsto (fun z : S.carrier × Y.carrier => z.1)
            (𝓝 (s,y)) (𝓝 s) := continuous_fst.continuousAt
        have germ : (fun z : S.carrier × Y.carrier => transG P k l z.1 • z.2)
            =ᶠ[𝓝 (s,y)] (fun z => transG Q k l z.1 • z.2) := by
          filter_upwards [fst.eventually overlap] with z hz
          exact (hz z.2).symm
        exact congrArg (fun A : (S.model × Y.model) →L[ℂ] Y.model =>
          A ((D.horizontal k s).lift y v))
          (germ.mfderiv_eq (I := (modelI S).prod (modelI Y)) (I' := modelI Y)) }
  refine ⟨DQ, ?_⟩
  intro k p x hk hp v
  rw [domains] at hk
  exact hol k p x hk hp v

end

/-- The effective quotient and its coefficient comparison are constructed
from the original principal geometry and holomorphic action. In this
presentation a holomorphic horizontal lift forces the effective infinitesimal
action to annihilate the Dolbeault image of the Atiyah class. The right
side is the class of the zero form in the vertical direct image. -/
theorem holomorphicLiftKillsEffectiveAtiyahImage
    {R S G Y : ComplexManifold.{0}} [Group G.carrier] [MulAction G.carrier Y.carrier]
    (P : PrincipalGeometry R S G) (h : HolomorphicAction G Y)
    (d : FiniteDimensional ℂ (HField Y)) :
    let _ := NormedSpace.restrictScalars ℝ ℂ S.model
    let _ := NormedSpace.restrictScalars ℝ ℂ Y.model
    ∃ (E : EffectiveGroup G Y) (T : ComplexManifold.{0}) (Q : PrincipalGeometry T S E.H)
      (p : R.carrier → T.carrier),
      Reduction.Presents P E T Q p ∧
      ProjectedComparison P Q h E.action d ∧
      ((∃ D : RelativeConnection P Y, HolomorphicInProductCharts D) →
        hat11 Q E.action (dolbeault Q (adCoeff Q) (atiyahClass Q)) =
          class11 (zeroMixedRepresentative Q (verticalCoeff E.action))) := by
  let _ := NormedSpace.restrictScalars ℝ ℂ S.model
  let _ := NormedSpace.restrictScalars ℝ ℂ Y.model
  obtain ⟨E, T, Q, p, pres, comparison, _⟩ :=
    verticalFieldDolbeaultComparison P h d
  refine ⟨E, T, Q, p, pres, comparison, ?_⟩
  intro lift
  obtain ⟨D, hol⟩ := lift
  obtain ⟨_, _, _, _, _, _, domains, _, labels⟩ := pres
  have tr : ∀ i j s, s ∈ (baseCover P).U i → s ∈ (baseCover P).U j →
      ∀ y : Y.carrier, transG Q i j s • y = transG P i j s • y := by
    intro i j s hi hj y
    rw [labels i j s hi hj]
    exact E.on_fiber _ _
  obtain ⟨DQ, holQ⟩ := transportHolomorphicLift Q domains tr D hol
  have hz := fieldImageVanishes E.action d DQ holQ
  obtain ⟨J, hmap, _, _, htau⟩ := comparison.2.2.2
  calc
    hat11 Q E.action (dolbeault Q (adCoeff Q) (atiyahClass Q)) =
        J (tau11 Q E.action (dolbeault Q (adCoeff Q) (atiyahClass Q))) :=
      (htau _).symm
    _ = J (class11 (zeroMixedRepresentative Q (fieldCoeff E.action))) :=
      congrArg J hz
    _ = class11 (zeroMixedRepresentative Q (verticalCoeff E.action)) := by
      -- Fiber evaluation precomposes each scalar test, preserving the zero table.
      refine (hmap _).trans ?_
      rfl

end ComplexFiberBundle.Geometry.AssociatedBundles.VerticalFields

end
