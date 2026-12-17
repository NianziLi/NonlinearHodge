import ComplexFiberBundle.Geometry.Twisting.LiftWeights
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
Li–Sheng, §6.1, Proposition 6.9. We derive smoothness and preservation
of the relative fundamental form for the product horizontal operator.
The proof differentiates the chart pullback identity. Symmetry of the
second derivative identifies the resulting terms with Lie brackets.
-/

namespace ComplexFiberBundle.Geometry.Twisting.TwistedLifts.LiftConstruction

noncomputable section

open Filter Set TopologicalSpace
open scoped Manifold ContDiff Topology
open NzLean.DifferentialGeometry.Bundle214
open NzLean.ComplexGeometry.Definition21

set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6
set_option maxHeartbeats 2700000

universe u v w z

abbrev ModelForm (F : Type u) [NormedAddCommGroup F] [NormedSpace ℝ F] :=
  F →L[ℝ] F →L[ℝ] ℝ

section Differential

variable {E D : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup D] [NormedSpace ℝ D]

def pushField (k : E → D) (V : E → E) (q : E) : D := fderiv ℝ k q (V q)

private theorem push_diff {k : E → D} {V : E → E} {p : E}
    (hk : ContDiffAt ℝ ∞ k p) (hv : DifferentiableAt ℝ V p) :
    DifferentiableAt ℝ (pushField k V) p := by
  have h : ContDiffAt ℝ ∞ (fderiv ℝ k) p := hk.fderiv_right (by simp)
  exact (h.differentiableAt (by simp)).clm_apply hv

private theorem push_derivative {k : E → D} {V : E → E} {p : E}
    (hk : ContDiffAt ℝ ∞ k p) (hv : DifferentiableAt ℝ V p) (t : E) :
    fderiv ℝ (pushField k V) p t =
      fderiv ℝ k p (fderiv ℝ V p t) + fderiv ℝ (fderiv ℝ k) p t (V p) := by
  have h : ContDiffAt ℝ ∞ (fderiv ℝ k) p := hk.fderiv_right (by simp)
  have hd := (h.differentiableAt (by simp)).hasFDerivAt.clm_apply hv.hasFDerivAt
  refine (congrArg (fun L : E →L[ℝ] D => L t) hd.fderiv).trans ?_
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.flip_apply]

/-- The equation Dk(R) = b eliminates the second derivative of k. -/
theorem push_bracket {k : E → D} {R V : E → E} {p : E} {b : D}
    (hk : ContDiffAt ℝ ∞ k p) (hr : DifferentiableAt ℝ R p)
    (hv : DifferentiableAt ℝ V p) (h : pushField k R =ᶠ[𝓝 p] fun _ => b) :
    fderiv ℝ (pushField k V) p (R p) =
      fderiv ℝ k p (fderiv ℝ V p (R p) - fderiv ℝ R p (V p)) := by
  have hz : fderiv ℝ (pushField k R) p (V p) = 0 := by
    rw [h.fderiv_eq]
    simp
  rw [push_derivative hk hr] at hz
  have hs : fderiv ℝ (fderiv ℝ k) p (R p) (V p) =
      fderiv ℝ (fderiv ℝ k) p (V p) (R p) :=
    hk.isSymmSndFDerivAt (by simp) _ _
  have hn : fderiv ℝ (fderiv ℝ k) p (V p) (R p) =
      -fderiv ℝ k p (fderiv ℝ R p (V p)) := by
    calc
      _ = -fderiv ℝ k p (fderiv ℝ R p (V p)) +
          (fderiv ℝ k p (fderiv ℝ R p (V p)) +
            fderiv ℝ (fderiv ℝ k) p (V p) (R p)) := by abel
      _ = _ := by rw [hz, add_zero]
  rw [push_derivative hk hv, hs, hn, map_sub, sub_eq_add_neg]

private theorem pairing_derivative {k : E → D} {A : D → ModelForm D}
    {U W : E → D} {p t : E}
    (hk : ContDiffAt ℝ ∞ k p) (hA : ContDiffAt ℝ ∞ A (k p))
    (hu : DifferentiableAt ℝ U p) (hw : DifferentiableAt ℝ W p)
    (ht : fderiv ℝ k p t = 0) :
    fderiv ℝ (fun q => A (k q) (U q) (W q)) p t =
      A (k p) (fderiv ℝ U p t) (W p) + A (k p) (U p) (fderiv ℝ W p t) := by
  have hd := (((hA.differentiableAt (by simp)).hasFDerivAt.comp p
    (hk.differentiableAt (by simp)).hasFDerivAt).clm_apply
      hu.hasFDerivAt).clm_apply hw.hasFDerivAt
  refine (congrArg (fun L : E →L[ℝ] ℝ => L t) hd.fderiv).trans ?_
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.flip_apply, Function.comp_apply, ht, map_zero,
    ContinuousLinearMap.zero_apply, add_zero]
  ring

end Differential

variable {B F : Type u} {X : Type v} {S : Type w} {Y : Type z}
  [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedSpace ℂ B]
  [IsScalarTower ℝ ℂ B] [FiniteDimensional ℂ B]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace (B × F) X] [IsManifold 𝓘(ℝ, B × F) ∞ X]
  [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  [ChartedSpace B S] [IsManifold 𝓘(ℂ, B) 1 S]
  [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y]
  [ChartedSpace F Y] [IsManifold 𝓘(ℝ, F) ∞ Y]
  (P : ComplexFiberBundleOver B F X S Y) (H : Dolbeault P)
  (g : VerticalMetric P)

/-- The common form on Y expressed in a fixed fiber chart. -/
def modelCoefficients (Ω : Y → ModelForm F) (y : Y) (z : F) : ModelForm F :=
  let L : F →L[ℝ] F := mfderiv 𝓘(ℝ, F) 𝓘(ℝ, F) (back F y) z
  let A := Ω (back F y z)
  ((A.comp L).flip.comp L).flip

def fiberCoordinates (t : OpenPartialHomeomorph X (S × Y))
    (a : X) (q : B × F) : F :=
  (chartAt F (t a).2) (t (back (B × F) a q)).2

def productCoordinates (t : OpenPartialHomeomorph X (S × Y))
    (a : X) (e : OpenPartialHomeomorph S B) (q : B × F) : B × F :=
  (e (P.f (back (B × F) a q)), fiberCoordinates t a q)

def inverseCoordinates (t : OpenPartialHomeomorph X (S × Y))
    (a : X) (e : OpenPartialHomeomorph S B) (z : B × F) : B × F :=
  (chartAt (B × F) a) (t.symm (e.symm z.1, back F (t a).2 z.2))

/-- A smooth product chart over O. The differential equation for the
horizontal operator prescribes its product components (b,0).
The pullback identity is evaluated on arbitrary vertical vectors.
Preservation and lifting of the horizontal field are proved separately. -/
structure SymplecticProduct (Ω : Y → ModelForm F) (O : Set S) where
  opened : IsOpen O
  triv : OpenPartialHomeomorph X (S × Y)
  source : triv.source = P.f ⁻¹' O
  target : triv.target = O ×ˢ Set.univ
  first : ∀ x, P.f x ∈ O → (triv x).1 = P.f x
  forward : ∀ a, P.f a ∈ O → ∀ e : OpenPartialHomeomorph S B,
    e ∈ atlas B S → P.f a ∈ e.source →
    ∀ᶠ q in 𝓝 (center (B × F) a), ContDiffAt ℝ ∞ (productCoordinates P triv a e) q
  backward : ∀ a, P.f a ∈ O → ∀ e : OpenPartialHomeomorph S B,
    e ∈ atlas B S → P.f a ∈ e.source →
    ∀ᶠ z in 𝓝 (productCoordinates P triv a e (center (B × F) a)),
      ContDiffAt ℝ ∞ (inverseCoordinates triv a e) z
  horizontal : Family B F X
  straight : ∀ a, P.f a ∈ O → ∀ b,
    ∀ᶠ q in 𝓝 (center (B × F) a),
      pushField (baseCoords P a) (fieldCoords a (sample P.f horizontal a b)) q = b ∧
      pushField (fiberCoordinates triv a) (fieldCoords a (sample P.f horizontal a b)) q = 0
  pullback : ∀ a, P.f a ∈ O → ∀ᶠ q in 𝓝 (center (B × F) a),
    ∀ u v : Fiber P (back (B × F) a q),
      omegaValue P g (back (B × F) a q) u v =
        modelCoefficients Ω (triv a).2 (fiberCoordinates triv a q)
          (fderiv ℝ (fiberCoordinates triv a) q
            (chartTransport a q (inc P (back (B × F) a q) u)))
          (fderiv ℝ (fiberCoordinates triv a) q
            (chartTransport a q (inc P (back (B × F) a q) v)))

variable {Ω : Y → ModelForm F} {O : Set S}

private theorem base_transition (C : SymplecticProduct P g Ω O)
    (a : X) (ha : P.f a ∈ O) (e e' : OpenPartialHomeomorph S B)
    (he : e ∈ atlas B S) (he' : e' ∈ atlas B S)
    (hs : P.f a ∈ e.source) (hs' : P.f a ∈ e'.source) :
    ContDiffAt ℝ ∞ (fun r => e' (e.symm r)) (e (P.f a)) := by
  let y := (C.triv a).2
  let c := chartAt (B × F) a
  let k (r : B) := C.triv.symm (e.symm r, y)
  have hsrc : a ∈ C.triv.source := by
    rw [C.source]
    exact ha
  have hpair : (P.f a, y) = C.triv a := by
    unfold y
    rw [← C.first a ha] <;> rfl
  have hka : k (e (P.f a)) = a := by
    unfold k
    rw [e.left_inv hs, hpair, C.triv.left_inv hsrc]
  have hcoord : productCoordinates P C.triv a e (center (B × F) a) =
      (e (P.f a), center F y) := by
    unfold productCoordinates fiberCoordinates
    rw [back_center] <;> rfl
  have hi := (C.backward a ha e he hs).self_of_nhds
  rw [hcoord] at hi
  have hg : ContDiffAt ℝ ∞ (fun r => c (k r)) (e (P.f a)) := by
    have hline : ContDiffAt ℝ ∞ (fun r : B => (r, center F y)) (e (P.f a)) :=
      contDiffAt_id.prodMk contDiffAt_const
    have h := hi.comp (e (P.f a)) hline
    simpa only [Function.comp_def, inverseCoordinates, back_center, c, k, y] using h
  have hf : ContDiffAt ℝ ∞ (fun q => e' (P.f (back (B × F) a q)))
      (c (k (e (P.f a)))) := by
    rw [hka]
    exact (C.forward a ha e' he' hs').self_of_nhds.fst
  have ht : (e.symm (e (P.f a)), y) ∈ C.triv.target := by
    rw [e.left_inv hs, hpair]
    exact C.triv.map_source hsrc
  have hp : ContinuousAt (fun r : B => (e.symm r, y)) (e (P.f a)) :=
    (e.symm.continuousAt (e.map_source hs)).prodMk continuousAt_const
  have hkt : ContinuousAt k (e (P.f a)) :=
    (C.triv.symm.continuousAt ht).tendsto.comp hp.tendsto
  have hc : ∀ᶠ r in 𝓝 (e (P.f a)), k r ∈ c.source :=
    hkt.tendsto (c.open_source.mem_nhds (by rw [hka]; exact mem_chart_source _ _))
  have ht' : ∀ᶠ r in 𝓝 (e (P.f a)), (e.symm r, y) ∈ C.triv.target :=
    hp.tendsto (C.triv.open_target.mem_nhds ht)
  apply (hf.comp (f := fun r : B => c (k r))
    (g := fun q : B × F => e' (P.f (back (B × F) a q)))
    (e (P.f a)) hg).congr_of_eventuallyEq
  filter_upwards [hc, ht'] with r hr hr'
  have hk : P.f (k r) ∈ O := by
    have h := C.triv.map_target hr'
    rw [C.source] at h
    exact h
  have hproj : P.f (k r) = e.symm r :=
    (C.first (k r) hk).symm.trans (congrArg Prod.fst (C.triv.right_inv hr'))
  change e' (e.symm r) = e' (P.f (c.symm (c (k r))))
  rw [c.left_inv hr, hproj]

/-- Recover the real smooth base structure needed for the partition
of unity by restricting product charts to one fiber coordinate. -/
theorem real_manifold_of_products (Ω : Y → ModelForm F) (O : S → Set S)
    (C : ∀ s, SymplecticProduct P g Ω (O s)) (hO : ∀ s, s ∈ O s) (y : Y) :
    IsManifold 𝓘(ℝ, B) ∞ S := by
  have hcd (e e' : OpenPartialHomeomorph S B) (he : e ∈ atlas B S)
      (he' : e' ∈ atlas B S) :
      ContDiffOn ℝ ∞ (e.symm.trans e') (e.symm.trans e').source := by
    intro q hq
    let s := e.symm q
    let A := C s
    let x := A.triv.symm (s, y)
    have ht : (s, y) ∈ A.triv.target := by
      rw [A.target]
      exact ⟨hO s, Set.mem_univ _⟩
    have hx : P.f x ∈ O s := by
      have h := A.triv.map_target ht
      rw [A.source] at h
      exact h
    have hf : P.f x = e.symm q :=
      (A.first x hx).symm.trans (congrArg Prod.fst (A.triv.right_inv ht))
    have h := base_transition P g A x hx e e' he he'
      (by rw [hf]; exact e.map_target hq.1) (by rw [hf]; exact hq.2)
    rw [hf, e.right_inv hq.1] at h
    exact h.contDiffWithinAt
  have hg (e e' : OpenPartialHomeomorph S B) (he : e ∈ atlas B S)
      (he' : e' ∈ atlas B S) : e.symm.trans e' ∈ contDiffGroupoid ∞ 𝓘(ℝ, B) := by
    constructor
    · apply (hcd e e' he he').mono
      intro x hx
      first | exact hx.1 | exact hx.2 | exact hx
    · apply (hcd e' e he' he).mono
      intro x hx
      first | exact hx.1 | exact hx.2 | exact hx
  exact { compatible := by intros; apply hg <;> assumption }

private theorem inverse_forward (C : SymplecticProduct P g Ω O)
    (a : X) (ha : P.f a ∈ O) :
    inverseCoordinates C.triv a (chartAt B (P.f a)) ∘
      productCoordinates P C.triv a (chartAt B (P.f a)) =ᶠ[𝓝 (center (B × F) a)] id := by
  let t := C.triv
  let c := chartAt (B × F) a
  let e := chartAt B (P.f a)
  let d := chartAt F (t a).2
  have hs : a ∈ t.source := by
    change a ∈ C.triv.source
    rw [C.source]
    exact ha
  have hb := back_tendsto (B × F) a
  have hm : ∀ᶠ q in 𝓝 (center (B × F) a), back (B × F) a q ∈ t.source :=
    hb (t.open_source.mem_nhds hs)
  have hk : ∀ᶠ q in 𝓝 (center (B × F) a),
      (t (back (B × F) a q)).2 ∈ d.source :=
    ((t.continuousAt hs).snd.tendsto.comp hb)
      (d.open_source.mem_nhds (mem_chart_source _ _))
  filter_upwards [hm, hk, in_charts P a] with q hq hd hc
  have ho : P.f (back (B × F) a q) ∈ O := by
    have hq' : back (B × F) a q ∈ C.triv.source := hq
    rw [C.source] at hq'
    exact hq'
  change c (t.symm (e.symm (e (P.f (back (B × F) a q))),
      d.symm (d (t (back (B × F) a q)).2))) = q
  rw [e.left_inv hc.2, d.left_inv hd, ← C.first _ ho]
  change c (t.symm (t (back (B × F) a q))) = q
  rw [t.left_inv hq]
  exact c.right_inv hc.1

/-- Differentiating the inverse product chart identifies the horizontal
field in straight with the inverse differential on (b,0). -/
theorem product_regular (C : SymplecticProduct P g Ω O)
    (a : X) (ha : P.f a ∈ O) (b : B) :
    RegularAt a (sample P.f C.horizontal a b) := by
  let e := chartAt B (P.f a)
  let p := center (B × F) a
  let f := productCoordinates P C.triv a e
  let k : B × F → B × F := inverseCoordinates (F := F) C.triv a e
  let R := fieldCoords a (sample P.f C.horizontal a b)
  have hf : ∀ᶠ q in 𝓝 p, ContDiffAt ℝ ∞ f q :=
    C.forward a ha e (chart_mem_atlas _ _) (mem_chart_source _ _)
  have hk : ∀ᶠ z in 𝓝 (f p), ContDiffAt ℝ ∞ k z :=
    C.backward a ha e (chart_mem_atlas _ _) (mem_chart_source _ _)
  have hD : ContDiffAt ℝ ∞ (fderiv ℝ k) (f p) :=
    hk.self_of_nhds.fderiv_right (by simp)
  have hreg : ContDiffAt ℝ ∞ (fun q => fderiv ℝ k (f q) (b, (0 : F))) p :=
    (hD.comp p hf.self_of_nhds).clm_apply contDiffAt_const
  have he : ∀ᶠ q in 𝓝 p, k ∘ f =ᶠ[𝓝 q] id :=
    eventually_eventually_nhds.mpr (inverse_forward P g C a ha)
  unfold RegularAt
  apply hreg.congr_of_eventuallyEq
  filter_upwards [he, hf, hf.self_of_nhds.continuousAt.tendsto.eventually hk,
    C.straight a ha b] with q hq hd hi hr
  have h₁ : HasFDerivAt (baseCoords P a) (fderiv ℝ (baseCoords P a) q) q :=
    (hd.fst.differentiableAt (by simp)).hasFDerivAt
  have h₂ : HasFDerivAt (fiberCoordinates (F := F) C.triv a)
      (fderiv ℝ (fiberCoordinates (F := F) C.triv a) q) q :=
    (hd.snd.differentiableAt (by simp)).hasFDerivAt
  have hdf : HasFDerivAt f ((fderiv ℝ (baseCoords P a) q).prod
      (fderiv ℝ (fiberCoordinates (F := F) C.triv a) q)) q := h₁.prodMk h₂
  have hcomp := (hi.differentiableAt (by simp)).hasFDerivAt.comp q hdf
  have hid : HasFDerivAt (k ∘ f) (ContinuousLinearMap.id ℝ (B × F)) q :=
    (hasFDerivAt_id (𝕜 := ℝ) q).congr_of_eventuallyEq hq
  have happ := congrArg (fun L : (B × F) →L[ℝ] (B × F) => L (R q))
    (hid.unique hcomp)
  change R q = fderiv ℝ k (f q)
    (pushField (baseCoords P a) R q, pushField (fiberCoordinates C.triv a) R q) at happ
  change pushField (baseCoords P a) R q = b ∧
    pushField (fiberCoordinates C.triv a) R q = 0 at hr
  rw [hr.1, hr.2] at happ
  exact happ

private theorem vertical_first (a : X) (U : ∀ x, Fiber P x) :
    pushField (baseCoords P a) (fieldCoords a (verticalField P U))
      =ᶠ[𝓝 (center (B × F) a)] fun _ => 0 := by
  let c := chartAt (B × F) a
  filter_upwards [in_charts P a] with q hq
  let y := c.symm q
  have hy : y ∈ c.source := c.symm.map_source hq.1
  have ey : (chartAt (B × F) a) y = q := c.right_inv hq.1
  have h := baseCoords_deriv P a y hy hq.2 (inc P y (U y))
  have hv : baseDifferential P y (inc P y (U y)) = 0 := (U y).property
  rw [ey, hv, map_zero] at h
  exact h

private theorem push_field {D : Type u} [NormedAddCommGroup D] [NormedSpace ℝ D]
    (a : X) (R V : X → B × F) (k : B × F → D) (b : D)
    (hk : ContDiffAt ℝ ∞ k (center (B × F) a))
    (hr : RegularAt a R) (hv : RegularAt a V)
    (h : pushField k (fieldCoords a R) =ᶠ[𝓝 (center (B × F) a)] fun _ => b) :
    fderiv ℝ (pushField k (fieldCoords a V)) (center (B × F) a) (R a) =
      fderiv ℝ k (center (B × F) a) (tangentBracket a R V) := by
  unfold RegularAt at hr hv
  have he := push_bracket (p := center (B × F) a) hk
    (hr.differentiableAt (by simp)) (hv.differentiableAt (by simp)) h
  simp only [coords_center] at he
  exact he

private theorem bracket_of_constant (a : X) (R : X → B × F) (b : B)
    (hr : RegularAt a R)
    (hs : pushField (baseCoords P a) (fieldCoords a R)
      =ᶠ[𝓝 (center (B × F) a)] fun _ => b)
    (U : ∀ x, Fiber P x) (hu : VRegular P a U) :
    inc P a (br P H a R U) = tangentBracket a R (verticalField P U) := by
  let v := tangentBracket a R (verticalField P U)
  have hv : baseDifferential P a v = 0 := by
    rw [← projection_derivative P a]
    have hd := push_field a R (verticalField P U) (baseCoords P a) b
      (baseCoords_smooth P a) hr hu.1 hs
    unfold v
    rw [← hd, (vertical_first P a U).fderiv_eq]
    simp
  let u : Fiber P a := ⟨v, hv⟩
  have hret : project P H a (inc P a u) = u := project_inc P H a u
  exact congrArg (inc P a) hret

/-- A vertical coefficient on an open chart has genuinely vertical
brackets with all smooth vertical test germs. This also removes the
auxiliary projection from the infinitesimal automorphism equations. -/
theorem bracket_of_vertical_germ (a : X) (Z : X → B × F)
    (hr : RegularAt a Z)
    (hz : ∀ᶠ x in 𝓝 a, baseDifferential P x (Z x) = 0)
    (U : ∀ x, Fiber P x) (hu : VRegular P a U) :
    inc P a (br P H a Z U) = tangentBracket a Z (verticalField P U) := by
  refine bracket_of_constant P H a Z 0 hr ?_ U hu
  let c := chartAt (B × F) a
  filter_upwards [in_charts P a, (back_tendsto (B × F) a).eventually hz] with q hq hv
  let y := c.symm q
  have hy : y ∈ c.source := c.symm.map_source hq.1
  have ey : (chartAt (B × F) a) y = q := c.right_inv hq.1
  have h := baseCoords_deriv P a y hy hq.2 (Z y)
  have hzero : baseDifferential P y (Z y) = 0 := hv
  rw [ey, hzero, map_zero] at h
  exact h

/-- For any smooth right inverse the sampled field is projectable.
The underlying bracket is independent of the chosen retraction. -/
theorem bracket_lift (L : Family B F X)
    (hL : ∀ x b, baseDifferential P x (L x b) = b)
    (hs : FamilySmooth P.f L) (a : X) (b : B)
    (U : ∀ x, Fiber P x) (hu : VRegular P a U) :
    inc P a (br P H a (sample P.f L a b) U) =
      tangentBracket a (sample P.f L a b) (verticalField P U) := by
  have hp : pushField (baseCoords P a) (fieldCoords a (sample P.f L a b))
      =ᶠ[𝓝 (center (B × F) a)] fun _ => b := by
    let c := chartAt (B × F) a
    filter_upwards [in_charts P a] with q hq
    let y := c.symm q
    have hy : y ∈ c.source := c.symm.map_source hq.1
    have ey : (chartAt (B × F) a) y = q := c.right_inv hq.1
    let t := baseFrame (B := B) (P.f a) (P.f y) b
    have h := baseCoords_deriv P a y hy hq.2 (L y t)
    rw [ey, hL y t] at h
    exact h.trans (chartPush_pull ℂ B (P.f a) (P.f y) hq.2 b)
  exact bracket_of_constant P H a (sample P.f L a b) b (hs a b) hp U hu

private theorem horizontal_vertical (C : SymplecticProduct P g Ω O)
    (a : X) (ha : P.f a ∈ O) (b : B) (U : ∀ x, Fiber P x)
    (hu : VRegular P a U) :
    inc P a (br P H a (sample P.f C.horizontal a b) U) =
      tangentBracket a (sample P.f C.horizontal a b) (verticalField P U) := by
  exact bracket_of_constant P H a (sample P.f C.horizontal a b) b
    (product_regular P g C a ha b) ((C.straight a ha b).mono fun _ h => h.1) U hu

private theorem centered_pullback (C : SymplecticProduct P g Ω O)
    (a : X) (ha : P.f a ∈ O) (u v : Fiber P a) :
    omegaValue P g a u v =
      modelCoefficients Ω (C.triv a).2
        (fiberCoordinates C.triv a (center (B × F) a))
        (fderiv ℝ (fiberCoordinates C.triv a) (center (B × F) a) (inc P a u))
        (fderiv ℝ (fiberCoordinates C.triv a) (center (B × F) a) (inc P a v)) := by
  have h := (C.pullback a ha).self_of_nhds
  rw [back_center] at h
  simpa only [transport_center] using h u v

/-- The model form depends only on the fiber coordinate. Differentiating
its pullback along the product horizontal field proves preservation. -/
theorem product_preserves
    (hsym : ∀ a (v w : Fiber P a), g a v w = g a w v)
    (hJ : ∀ a (v w : Fiber P a), g a (P.J a v) w = -g a v (P.J a w))
    (hΩ : ∀ y, ContDiffAt ℝ ∞ (modelCoefficients Ω y) (center F y))
    (C : SymplecticProduct P g Ω O) (a : X) (ha : P.f a ∈ O)
    (b : B) (U W : ∀ x, Fiber P x) (hu : VRegular P a U) (hw : VRegular P a W) :
    lieOmega P H g a (sample P.f C.horizontal a b) U W = 0 := by
  let p := center (B × F) a
  let R := sample P.f C.horizontal a b
  let k : B × F → F := fiberCoordinates C.triv a
  let A := modelCoefficients Ω (C.triv a).2
  let V (Z : ∀ x, Fiber P x) := pushField k (fieldCoords a (verticalField P Z))
  have hk : ContDiffAt ℝ ∞ k p :=
    (C.forward a ha (chartAt B (P.f a)) (chart_mem_atlas _ _)
      (mem_chart_source _ _)).self_of_nhds.snd
  have hA : ContDiffAt ℝ ∞ A (k p) := by
    have he : k p = center F (C.triv a).2 := by
      unfold k p fiberCoordinates
      rw [back_center]
    rw [he]
    exact hΩ _
  have hr : RegularAt a R := product_regular P g C a ha b
  have hs : pushField k (fieldCoords a R) =ᶠ[𝓝 p] fun _ => 0 :=
    (C.straight a ha b).mono fun _ h => h.2
  have hzero : fderiv ℝ k p (R a) = 0 := by
    have h := hs.eq_of_nhds
    change fderiv ℝ k p (fieldCoords a R (center (B × F) a)) = 0 at h
    rw [coords_center] at h
    exact h
  have hV (Z : ∀ x, Fiber P x) (hz : VRegular P a Z) :
      DifferentiableAt ℝ (V Z) p := by
    have hd : ContDiffAt ℝ ∞ (fieldCoords a (verticalField P Z)) p := hz.1
    exact push_diff hk (hd.differentiableAt (by simp))
  have hD (Z : ∀ x, Fiber P x) (hz : VRegular P a Z) :
      fderiv ℝ (V Z) p (R a) = fderiv ℝ k p (inc P a (br P H a R Z)) := by
    exact (push_field a R (verticalField P Z) k 0 hk hr hz.1 hs).trans
      (congrArg (fderiv ℝ k p) (horizontal_vertical P H g C a ha b Z hz).symm)
  have h0 (Z : ∀ x, Fiber P x) : V Z p = fderiv ℝ k p (inc P a (Z a)) := by
    change fderiv ℝ k p (fieldCoords a (verticalField P Z) (center (B × F) a)) = _
    rw [coords_center]
    rfl
  have heval : metricEntry P g a (turn P U) W =ᶠ[𝓝 p]
      fun q => A (k q) (V U q) (V W q) := by
    filter_upwards [C.pullback a ha] with q hq
    exact hq (U (back (B × F) a q)) (W (back (B × F) a q))
  have evol : fderiv ℝ (metricEntry P g a (turn P U) W) p (R a) =
      omegaValue P g a (br P H a R U) (W a) +
        omegaValue P g a (U a) (br P H a R W) := by
    rw [heval.fderiv_eq]
    refine (pairing_derivative hk hA (hV U hu) (hV W hw) hzero).trans ?_
    rw [hD U hu, hD W hw, h0 U, h0 W,
      centered_pullback P g C a ha (br P H a R U) (W a),
      centered_pullback P g C a ha (U a) (br P H a R W)]
  rw [lie_formula P H g hsym hJ]
  change fderiv ℝ (metricEntry P g a (turn P U) W) p (R a) -
    omegaValue P g a (br P H a R U) (W a) -
    omegaValue P g a (U a) (br P H a R W) = 0
  rw [evol]
  abel

end

end ComplexFiberBundle.Geometry.Twisting.TwistedLifts.LiftConstruction
