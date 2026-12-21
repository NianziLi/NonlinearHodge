import NonlinearBKNMorphism.Geometry.HiggsBundles.PrincipalPartialFormDifference
import Mathlib.Tactic.Abel

/-!
Li–Sheng, arXiv:2602.13838v3, §5, Definition 5.3, line 1845.
This is the independence step for the Dolbeault derivative of the Higgs
field. Adjoint-valued forms are represented by horizontal equivariant
forms on the principal bundle, as in PrincipalPartialFormDifference.
-/

namespace NzLean.NonlinearHarmonicMetrics.AdjointCovariantVariationType

noncomputable section

open scoped ContDiff Manifold Topology
open Filter
open NzLean.RelativelyKahlerFibrations.Lemma426
open NzLean.NonlinearHarmonicMetrics.PrincipalPartialFormDifference
open NzLean.NonlinearHarmonicMetrics.CompatibleConnectionProjection (induced)

section GroupCalculus

variable {H L : Type} [NormedAddCommGroup L] [NormedSpace ℂ L]
  [Group H] [TopologicalSpace H] [ChartedSpace L H]

def innerMap (g x : H) : H := g * x * g⁻¹

private theorem innerMap_one (g : H) : innerMap g 1 = 1 := by
  simp [innerMap]

/-- The adjoint representation, obtained by differentiating conjugation. -/
def adjointAt (g : H) : L →L[ℂ] L :=
  tangentD ℂ L L (innerMap g) 1

/-- The complex Lie bracket is the derivative of Ad at the identity,
written in the distinguished tangent chart at the identity. -/
def groupBracket : L →L[ℂ] (L →L[ℂ] L) :=
  fderiv ℂ (fun z : L => adjointAt (L := L) ((chartAt L (1 : H)).symm z))
    ((chartAt L (1 : H)) 1)

variable [LieGroup 𝓘(ℂ,L) ∞ H]

private theorem innerMap_diff (g : H) :
    MDifferentiableAt 𝓘(ℂ,L) 𝓘(ℂ,L) (innerMap g) 1 := by
  have hc (k : H) : ContMDiffAt 𝓘(ℂ,L) 𝓘(ℂ,L) ∞ (fun _ : H => k) 1 := by
    apply contMDiffAt_const
  have hi : ContMDiffAt 𝓘(ℂ,L) 𝓘(ℂ,L) ∞ (id : H → H) 1 := by
    apply contMDiffAt_id
  exact (((hc g).mul hi).mul (hc g⁻¹)).mdifferentiableAt (by simp)

private theorem adjointAt_mul (g k : H) :
    adjointAt (L := L) (g * k) =
      (adjointAt (L := L) g).comp (adjointAt (L := L) k) := by
  have he : innerMap (g * k) = innerMap g ∘ innerMap k := by
    funext x
    simp only [innerMap, Function.comp_apply, mul_inv_rev, mul_assoc]
  have hd : MDifferentiableAt 𝓘(ℂ,L) 𝓘(ℂ,L) (innerMap g) (innerMap k 1) := by
    rw [innerMap_one]
    exact innerMap_diff g
  have ht : tangentD ℂ L L (innerMap g ∘ innerMap k) 1 =
      (tangentD ℂ L L (innerMap g) (innerMap k 1)).comp
        (tangentD ℂ L L (innerMap k) 1) :=
    (hd.hasMFDerivAt.comp (1 : H)
      (innerMap_diff (L := L) k).hasMFDerivAt).mfderiv
  rw [innerMap_one] at ht
  unfold adjointAt
  rw [he]
  exact ht

private theorem adjointAt_innerMap (g k : H) :
    (adjointAt (L := L) (innerMap g k)).comp (adjointAt (L := L) g) =
      (adjointAt (L := L) g).comp (adjointAt (L := L) k) := by
  have h : innerMap g k * g = g * k := by
    simp [innerMap, mul_assoc]
  rw [← adjointAt_mul, ← adjointAt_mul, h]

private theorem innerMap_chart (g : H) :
    HasFDerivAt (fun z : L => chartAt L (innerMap g 1)
        (innerMap g ((chartAt L (1 : H)).symm z)))
      (adjointAt (L := L) g) ((chartAt L (1 : H)) 1) := by
  have h := (innerMap_diff (L := L) g).hasMFDerivAt
  exact h.2.hasFDerivAt (Filter.mem_of_superset Filter.univ_mem
    (fun w _ => ⟨w, rfl⟩))

/-- Differentiating Ad(gkg⁻¹) Ad(g) = Ad(g) Ad(k) at k = 1
proves equivariance of the bracket. -/
private theorem bracket_adjoint (g : H) (u v : L) :
    groupBracket (H := H) (adjointAt (L := L) g u) (adjointAt (L := L) g v) =
      adjointAt (L := L) g (groupBracket (H := H) u v) := by
  let e := chartAt L (1 : H)
  let a : L := e 1
  let D := adjointAt (L := L) g
  let F : L → (L →L[ℂ] L) := fun z => adjointAt (L := L) (e.symm z)
  let K : L → L := fun z => e (innerMap g (e.symm z))
  change fderiv ℂ F a (D u) (D v) = D (fderiv ℂ F a u v)
  by_cases hF : DifferentiableAt ℂ F a
  · let pre : (L →L[ℂ] L) →L[ℂ] (L →L[ℂ] L) :=
      (ContinuousLinearMap.compL ℂ L L L).flip D
    let post : (L →L[ℂ] L) →L[ℂ] (L →L[ℂ] L) :=
      ContinuousLinearMap.compL ℂ L L L D
    have hs : (1 : H) ∈ e.source := mem_chart_source L (1 : H)
    have ha : e.symm a = (1 : H) := e.left_inv hs
    have he : Tendsto e.symm (𝓝 a) (𝓝 (e.symm a)) :=
      e.symm.continuousAt (e.map_source hs)
    rw [ha] at he
    have hg : Tendsto (innerMap g) (𝓝 1) (𝓝 (innerMap g 1)) :=
      (innerMap_diff (L := L) g).continuousAt
    rw [innerMap_one] at hg
    have hn : ∀ᶠ z in 𝓝 a, innerMap g (e.symm z) ∈ e.source :=
      (hg.comp he) (e.open_source.mem_nhds hs)
    have hc : (fun z => pre (F (K z))) =ᶠ[𝓝 a] (fun z => post (F z)) := by
      refine hn.mono ?_
      intro z hz
      change (adjointAt (L := L) (e.symm (e (innerMap g (e.symm z))))).comp D =
        D.comp (adjointAt (L := L) (e.symm z))
      rw [e.left_inv hz]
      exact adjointAt_innerMap (L := L) g (e.symm z)
    have hk : HasFDerivAt K D a := by
      have hd := innerMap_chart (L := L) g
      rw [innerMap_one] at hd
      exact hd
    have hka : K a = a := by
      change e (innerMap g (e.symm a)) = e (1 : H)
      rw [ha, innerMap_one]
    have hf : HasFDerivAt F (fderiv ℂ F a) (K a) := by
      rw [hka]
      exact hF.hasFDerivAt
    have hl : HasFDerivAt (fun z => pre (F (K z)))
        (pre.comp ((fderiv ℂ F a).comp D)) a :=
      pre.hasFDerivAt.comp a (hf.comp a hk)
    have hr : HasFDerivAt (fun z => post (F z))
        (post.comp (fderiv ℂ F a)) a :=
      post.hasFDerivAt.comp a hF.hasFDerivAt
    have hd := (hl.congr_of_eventuallyEq hc.symm).unique hr
    exact congrArg (fun m : L →L[ℂ] (L →L[ℂ] L) => m u v) hd
  · simp [fderiv_zero_of_not_differentiableAt hF]

variable [NormedSpace ℝ L] [IsScalarTower ℝ ℂ L]

private theorem inverse_action (g : H) (v : L) :
    tangentD ℝ L L (fun h : H => g⁻¹ * h * g) 1 v =
      adjointAt (L := L) g⁻¹ v := by
  have hm : HasMFDerivAt 𝓘(ℝ,L) 𝓘(ℝ,L) (innerMap g⁻¹) (1 : H)
      ((adjointAt (L := L) g⁻¹).restrictScalars ℝ) :=
    ⟨(innerMap_diff (L := L) g⁻¹).continuousAt,
      ((innerMap_chart (L := L) g⁻¹).restrictScalars ℝ).hasFDerivWithinAt⟩
  have he : (fun h : H => g⁻¹ * h * g) = innerMap g⁻¹ := by
    funext h
    simp only [innerMap, inv_inv]
  rw [he]
  exact congrArg (fun m : L →L[ℝ] L => m v) hm.mfderiv

private theorem bracket_action (g : H) (x y : L) :
    groupBracket (H := H)
        (tangentD ℝ L L (fun h : H => g⁻¹ * h * g) 1 x)
        (tangentD ℝ L L (fun h : H => g⁻¹ * h * g) 1 y) =
      tangentD ℝ L L (fun h : H => g⁻¹ * h * g) 1
        (groupBracket (H := H) x y) := by
  simp only [inverse_action, bracket_adjoint]

end GroupCalculus

section LinearCalculus

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedSpace ℂ V] [IsScalarTower ℝ ℂ V]

private theorem castAct (r : ℝ) (x : V) : (r : ℂ) • x = r • x :=
  IsScalarTower.algebraMap_smul ℂ r x

private theorem splitScalar (z : ℂ) (x : V) :
    z • x = z.re • x + z.im • (Complex.I • x) := by
  rw [← castAct, ← castAct, ← mul_smul, ← add_smul, Complex.re_add_im]

variable {B L : Type}
  [NormedAddCommGroup B] [NormedSpace ℝ B]
  [NormedSpace ℂ B] [IsScalarTower ℝ ℂ B]
  [NormedAddCommGroup L] [NormedSpace ℝ L]
  [NormedSpace ℂ L] [IsScalarTower ℝ ℂ L]

/-- The real-vector condition for type (1,0) gives a complex linear map. -/
private def asComplex (f : B →L[ℝ] L)
    (h : ∀ x : B, f (Complex.I • x) = Complex.I • f x) : B →L[ℂ] L where
  toFun := fun x => f x
  map_add' := fun x y => map_add f x y
  map_smul' := by
    intro z x
    change f (z • x) = z • f x
    rw [splitScalar z x, map_add, map_smul f z.re, map_smul f z.im,
      h x, splitScalar z (f x)]
  cont := f.continuous

/-- Restrict both variables of a continuous complex bilinear map to ℝ. -/
private def realBilinear (b : L →L[ℂ] (L →L[ℂ] L)) :
    L →L[ℝ] (L →L[ℝ] L) := by
  let t : L →ₗ[ℝ] (L →L[ℝ] L) :=
    { toFun := fun x => (b x).restrictScalars ℝ
      map_add' := by
        intro x y
        apply ContinuousLinearMap.ext
        intro w
        change b (x + y) w = b x w + b y w
        exact congrArg (fun m : L →L[ℂ] L => m w) (map_add b x y)
      map_smul' := by
        intro r x
        apply ContinuousLinearMap.ext
        intro w
        change b (r • x) w = r • b x w
        rw [← castAct r x, ← castAct r (b x w)]
        exact congrArg (fun m : L →L[ℂ] L => m w) (map_smul b (r : ℂ) x) }
  exact t.mkContinuous ‖b‖ (by
    intro x
    refine ContinuousLinearMap.opNorm_le_bound (t x)
      (mul_nonneg (norm_nonneg b) (norm_nonneg x)) ?_
    intro y
    exact ((b x).le_opNorm y).trans
      (mul_le_mul_of_nonneg_right (b.le_opNorm x) (norm_nonneg y)))

private theorem smoothEval {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (b : L →L[ℂ] (L →L[ℂ] L)) {f g : E → L} {x : E}
    (hf : ContDiffAt ℝ ∞ f x) (hg : ContDiffAt ℝ ∞ g x) :
    ContDiffAt ℝ ∞ (fun z => b (f z) (g z)) x := by
  have hb : ContDiffAt ℝ ∞ (fun _ : E => realBilinear b) x := by
    apply contDiffAt_const
  exact (hb.clm_apply hf).clm_apply hg

end LinearCalculus

variable {B L T S H P : Type}
  [NormedAddCommGroup B] [NormedSpace ℝ B]
  [NormedAddCommGroup L] [NormedSpace ℝ L]
  [NormedAddCommGroup T] [NormedSpace ℝ T]
  [TopologicalSpace S] [ChartedSpace B S]
  [Group H] [TopologicalSpace H] [ChartedSpace L H]
  [TopologicalSpace P] [ChartedSpace T P]
  [NormedSpace ℂ L] [IsScalarTower ℝ ℂ L]
  [NormedSpace ℂ B] [IsScalarTower ℝ ℂ B]

variable (π : PrincipalAtlas ℝ B L T S H P)

/-- The alternating bracket of two Lie-algebra-valued one-forms. -/
def bracketWedge (a θ : P → T →L[ℝ] L) (p : P) (u v : T) : L :=
  groupBracket (H := H) (a p u) (θ p v) -
    groupBracket (H := H) (a p v) (θ p u)

/-- The exterior derivative in the chart centered at p, with the second
vector held fixed in the coordinate frame when taking each derivative. -/
def exteriorOne (θ : P → T →L[ℝ] L) (p : P) (u v : T) : L :=
  let ψ : T → P := (chartAt T p).symm
  let f : T → T → L := fun w z => θ (ψ z) (tangentD ℝ T T ψ z w)
  let x := (chartAt T p) p
  fderiv ℝ (f v) x u - fderiv ℝ (f u) x v

/-- The formula dθ + [A,θ] on P pulls back to the usual local formula
for the exterior covariant derivative in the adjoint representation. -/
def covariant (A : PrincipalConnection π) (θ : P → T →L[ℝ] L)
    (p : P) (u v : T) : L :=
  exteriorOne θ p u v + bracketWedge (H := H) A.form θ p u v

/-- Smoothness in the same moving coordinate frames as SmoothOne. -/
def SmoothTwo (β : P → T → T → L) : Prop :=
  ∀ (p : P) (u v : T),
    let ψ : T → P := (chartAt T p).symm
    ContDiffAt ℝ ∞ (fun z : T × T × T =>
      β (ψ z.1) (tangentD ℝ T T ψ z.1 z.2.1)
        (tangentD ℝ T T ψ z.1 z.2.2)) ((chartAt T p) p, u, v)

/-- A smooth horizontal equivariant alternating form whose descended
coefficients are continuous complex bilinear maps. Complex linearity in
both slots is precisely the type (2,0) condition on real tangent vectors. -/
def IsAdjointTwoZero (β : P → T → T → L) : Prop :=
  SmoothTwo β ∧
  (∀ (p : P) (u : T), β p u u = 0) ∧
  (∀ (p : P) (ξ : L) (v : T),
    β p (tangentD ℝ L T (fun g : H => π.act (p,g)) 1 ξ) v = 0 ∧
    β p v (tangentD ℝ L T (fun g : H => π.act (p,g)) 1 ξ) = 0) ∧
  (∀ (g : H) (p : P) (u v : T),
    β (π.act (p,g)) (tangentD ℝ T T (fun q : P => π.act (q,g)) p u)
      (tangentD ℝ T T (fun q : P => π.act (q,g)) p v) =
      tangentD ℝ L L (fun h : H => g⁻¹ * h * g) 1 (β p u v)) ∧
  ∃! c : P → B →L[ℂ] (B →L[ℂ] L),
    (∀ (p : P) (u v : T), β p u v =
      c p (tangentD ℝ T B π.proj p u) (tangentD ℝ T B π.proj p v)) ∧
    (∀ (p : P) (w : B), c p w w = 0) ∧
    (∀ (g : H) (p : P) (u v : B), c (π.act (p,g)) u v =
      tangentD ℝ L L (fun h : H => g⁻¹ * h * g) 1 (c p u v))

/-- The (1,1) projection is half the sum of β(X,Y) and β(JX,JY).
We evaluate on every linear splitting of dπ. These include the horizontal
lift of each connection by its splitting identity. -/
def mixedPart (β : P → T → T → L) (p : P)
    (s : {j : B →L[ℝ] T // ∀ w : B, tangentD ℝ T B π.proj p (j w) = w})
    (u v : B) : L :=
  (2 : ℝ)⁻¹ • (β p (s.val u) (s.val v) +
    β p (s.val (Complex.I • u)) (s.val (Complex.I • v)))

private def wedgeCoeff (c d : B →L[ℂ] L) : B →L[ℂ] (B →L[ℂ] L) :=
  let m : B →L[ℂ] (B →L[ℂ] L) :=
    ((ContinuousLinearMap.compL ℂ B L L).flip d).comp
      ((groupBracket (H := H) (L := L)).comp c)
  m - m.flip

private theorem smoothWedge {a θ : P → T →L[ℝ] L}
    (ha : SmoothOne T L (fun p u => a p u))
    (hθ : SmoothOne T L (fun p u => θ p u)) :
    SmoothTwo (bracketWedge (H := H) a θ) := by
  intro p u v
  let z := ((chartAt T p) p, u, v)
  let ψ : T → P := (chartAt T p).symm
  let C (η : P → T →L[ℝ] L) (w : T × T) : L :=
    η (ψ w.1) (tangentD ℝ T T ψ w.1 w.2)
  let j : T × T × T → T × T := fun w => (w.1,w.2.1)
  let k : T × T × T → T × T := fun w => (w.1,w.2.2)
  have hi : ContDiffAt ℝ ∞ (id : T × T × T → T × T × T) z := contDiffAt_id
  have hj : ContDiffAt ℝ ∞ j z := hi.fst.prodMk hi.snd.fst
  have hk : ContDiffAt ℝ ∞ k z := hi.fst.prodMk hi.snd.snd
  have hau : ContDiffAt ℝ ∞ (C a) (j z) := ha p u
  have hav : ContDiffAt ℝ ∞ (C a) (k z) := ha p v
  have htu : ContDiffAt ℝ ∞ (C θ) (j z) := hθ p u
  have htv : ContDiffAt ℝ ∞ (C θ) (k z) := hθ p v
  exact (smoothEval (groupBracket (H := H) (L := L))
    (hau.comp z hj) (htv.comp z hk)).sub
      (smoothEval (groupBracket (H := H) (L := L)) (hav.comp z hk) (htu.comp z hj))

private theorem wedge_type [LieGroup 𝓘(ℂ,L) ∞ H]
    (A : PrincipalConnection π) {a θ : P → T →L[ℝ] L}
    (ha : IsAdjointOneZero π a) (hθ : IsAdjointOneZero π θ) :
    IsAdjointTwoZero π (bracketWedge (H := H) a θ) := by
  refine ⟨smoothWedge (H := H) (a := a) (θ := θ) ha.1 hθ.1, ?_, ?_, ?_, ?_⟩
  · intro p u
    simp only [bracketWedge, sub_self]
  · intro p ξ v
    simp [bracketWedge, ha.2.1, hθ.2.1]
  · intro g p u v
    simp only [bracketWedge, ha.2.2.1, hθ.2.2.1, bracket_action, map_sub]
  · obtain ⟨c, ⟨hc, hcg, hci⟩, _⟩ := ha.2.2.2
    obtain ⟨d, ⟨hd, hdg, hdi⟩, _⟩ := hθ.2.2.2
    let k (p : P) : B →L[ℂ] (B →L[ℂ] L) :=
      wedgeCoeff (H := H) (asComplex (c p) (hci p)) (asComplex (d p) (hdi p))
    have hk (p : P) (u v : B) : k p u v =
        groupBracket (H := H) (c p u) (d p v) -
          groupBracket (H := H) (c p v) (d p u) := rfl
    have hf (p : P) (u v : T) : bracketWedge (H := H) a θ p u v =
        k p (tangentD ℝ T B π.proj p u) (tangentD ℝ T B π.proj p v) := by
      simp only [bracketWedge, hc, hd, hk]
    refine ⟨k, ⟨hf, ?_, ?_⟩, ?_⟩
    · intro p w
      rw [hk, sub_self]
    · intro g p u v
      simp only [hk, hcg, hdg, bracket_action, map_sub]
    · intro l hl
      funext p
      apply ContinuousLinearMap.ext
      intro u
      apply ContinuousLinearMap.ext
      intro v
      have h := (hl.1 p (A.horizontal p u) (A.horizontal p v)).symm.trans
        (hf p (A.horizontal p u) (A.horizontal p v))
      simpa only [A.splits] using h

private theorem mixedPart_zero {β : P → T → T → L}
    (hβ : IsAdjointTwoZero π β) : mixedPart π β = 0 := by
  obtain ⟨c, hc, _⟩ := hβ.2.2.2.2
  funext p s u v
  have hi : c p (Complex.I • u) (Complex.I • v) = -(c p u v) := by
    rw [map_smul (c p) Complex.I u, ContinuousLinearMap.smul_apply,
      map_smul (c p u) Complex.I v, smul_smul, Complex.I_mul_I, neg_one_smul]
  simp only [mixedPart, hc.1, s.property, hi, add_neg_cancel, smul_zero, Pi.zero_apply]

private theorem mixedPart_sub (β γ : P → T → T → L) :
    mixedPart π (β - γ) = mixedPart π β - mixedPart π γ := by
  funext p s u v
  simp only [mixedPart, Pi.sub_apply, smul_add, smul_sub]
  abel

/-- Definition 5.3, independence of the mixed covariant derivative.
The actual difference of connection forms represents a. Subtracting the
two covariant derivatives cancels dθ and leaves the alternating bracket.
The descended complex bilinear coefficients prove its pure bidegree. -/
theorem variation
    [IsManifold 𝓘(ℂ,B) ∞ S] [LieGroup 𝓘(ℂ,L) ∞ H]
    [IsManifold 𝓘(ℝ,T) ∞ P]
    (A A' : PrincipalConnection π) (hsame : induced A = induced A')
    (θ : P → T →L[ℝ] L) (hθ : IsAdjointOneZero π θ) :
    IsAdjointOneZero π (A'.form - A.form) ∧
    covariant π A' θ - covariant π A θ =
      bracketWedge (H := H) (A'.form - A.form) θ ∧
    IsAdjointTwoZero π (bracketWedge (H := H) (A'.form - A.form) θ) ∧
    mixedPart π (bracketWedge (H := H) (A'.form - A.form) θ) = 0 ∧
    mixedPart π (covariant π A' θ) = mixedPart π (covariant π A θ) := by
  have h := characterization π A A'
  obtain ⟨a, ⟨ha, hadd⟩, _⟩ := h.2.mp (h.1.mpr hsame)
  have hdif : A'.form - A.form = a := by
    rw [hadd]
    abel
  rw [hdif]
  have hD : covariant π A' θ - covariant π A θ = bracketWedge (H := H) a θ := by
    funext p u v
    simp only [covariant, bracketWedge, Pi.sub_apply, hadd, Pi.add_apply,
      ContinuousLinearMap.add_apply, map_add]
    abel
  have hw := wedge_type π A ha hθ
  have hz := mixedPart_zero π hw
  refine ⟨ha, hD, hw, hz, ?_⟩
  apply sub_eq_zero.mp
  rw [← mixedPart_sub π, hD]
  exact hz

end

end NzLean.NonlinearHarmonicMetrics.AdjointCovariantVariationType
