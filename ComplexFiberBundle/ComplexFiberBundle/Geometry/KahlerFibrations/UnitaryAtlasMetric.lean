import ComplexFiberBundle.Cohomology.Sheaves.FiberTangentSheaf
import ComplexFiberBundle.Geometry.KahlerFibrations.SmoothUnitaryGroupAtlas

/- Li–Sheng, Nonlinear harmonic bundles, §4, Lemma 4.3, line 1516.
The vertical tangent at a point over s is represented by the tangent
of the actual fiber X_s. The compatible product charts give coordinates
for testing smoothness of the vertical form. The proof descends the
model form by the chain rule and invariance under chart changes.
The family geometry, moduli spaces and comparison required for the
larger goal Theorem 1.16 (= 6.32) remain separate constructions. -/

namespace NzLean.RelativelyKahlerFibrations.Lemma43

open NonlinearHodge.PaperGeometry
open NonlinearHodge.PaperGeometry.AdaptedFrames
open scoped Manifold ContDiff

universe u v

/-- Evaluation on two tangent vectors at the same point. Real bilinearity
and the other conditions on a form are imposed in holomorphic coordinates. -/
abbrev PairField (V : Type*) (M : Type*) [NormedAddCommGroup V]
    [NormedSpace ℂ V] [TopologicalSpace M] [ChartedSpace V M] :=
  (x : M) → TangentSpace 𝓘(ℂ,V) x → TangentSpace 𝓘(ℂ,V) x → ℝ

/-- Pullback along a map between possibly different complex manifolds. -/
noncomputable def pairPull (V : Type*) (W : Type*) {M : Type*} {N : Type*}
    [NormedAddCommGroup V] [NormedSpace ℂ V]
    [NormedAddCommGroup W] [NormedSpace ℂ W]
    [TopologicalSpace M] [ChartedSpace V M]
    [TopologicalSpace N] [ChartedSpace W N]
    (e : M → N) (t : PairField W N) : PairField V M :=
  fun x a b => t (e x) (mfderiv 𝓘(ℂ,V) 𝓘(ℂ,W) e x a)
    (mfderiv 𝓘(ℂ,V) 𝓘(ℂ,W) e x b)

section Pullbacks

variable (V : Type*) (W : Type*) (Z : Type*)
    [NormedAddCommGroup V] [NormedSpace ℂ V]
    [NormedAddCommGroup W] [NormedSpace ℂ W]
    [NormedAddCommGroup Z] [NormedSpace ℂ Z]
    {M : Type*} {N : Type*} {P : Type*}
    [TopologicalSpace M] [ChartedSpace V M]
    [TopologicalSpace N] [ChartedSpace W N]
    [TopologicalSpace P] [ChartedSpace Z P]

private theorem pairPull_comp (e : M → N) (d : N → P)
    (he : MDifferentiable 𝓘(ℂ,V) 𝓘(ℂ,W) e)
    (hd : MDifferentiable 𝓘(ℂ,W) 𝓘(ℂ,Z) d) (t : PairField Z P) :
    pairPull V W e (pairPull W Z d t) = pairPull V Z (d ∘ e) t := by
  funext x a b
  unfold pairPull
  rw [mfderiv_comp x (hd (e x)) (he x)] <;> rfl

private theorem pairPull_cancel (e : M ≃ N)
    (he : MDifferentiable 𝓘(ℂ,V) 𝓘(ℂ,W) e)
    (hi : MDifferentiable 𝓘(ℂ,W) 𝓘(ℂ,V) e.symm) (t : PairField V M) :
    pairPull V W e (pairPull W V e.symm t) = t := by
  have h : (e.symm : N → M) ∘ (e : M → N) = id :=
    funext fun x => e.symm_apply_apply x
  rw [pairPull_comp V W V e e.symm he hi t, h]
  funext x a b
  unfold pairPull
  rw [mfderiv_id] <;> rfl

/-- Invariance under a transition a ∘ b⁻¹ gives equality of the two
pullbacks to the original fiber. -/
private theorem invariant_pull (a b : M ≃ N)
    (ha : MDifferentiable 𝓘(ℂ,V) 𝓘(ℂ,W) a)
    (hb : MDifferentiable 𝓘(ℂ,V) 𝓘(ℂ,W) b)
    (hbi : MDifferentiable 𝓘(ℂ,W) 𝓘(ℂ,V) b.symm)
    (t : PairField W N)
    (h : pairPull W W ((a : M → N) ∘ (b.symm : N → M)) t = t) :
    pairPull V W a t = pairPull V W b t := by
  have he : pairPull W V b.symm (pairPull V W a t) = t :=
    (pairPull_comp W V W b.symm a hbi ha t).trans h
  exact (pairPull_cancel V W b hb hbi (pairPull V W a t)).symm.trans
    (congrArg (pairPull V W b) he)

end Pullbacks

/-- A Kähler form expressed by smooth fields of real continuous bilinear
maps in holomorphic coordinates. Alternation, invariance under J and
positivity on (u,Ju) give the positive real (1,1)-form condition.
The cyclic derivative is the exterior derivative on coordinate vectors. -/
def KahlerInCharts (Y : ComplexManifold.{v})
    (t : PairField Y.model Y.carrier) : Prop :=
  letI : NormedSpace ℝ Y.model := NormedSpace.restrictScalars ℝ ℂ Y.model
  ∀ b : Y.carrier,
    ∃ c : Y.model → (Y.model →L[ℝ] Y.model →L[ℝ] ℝ),
      ∀ z : Y.model, z ∈ (chartAt Y.model b).target →
        ContDiffAt ℝ ∞ c z ∧
        (∀ a d : Y.model,
          pairPull Y.model Y.model (chartAt Y.model b).symm t z a d = c z a d) ∧
        (∀ a : Y.model, c z a a = 0) ∧
        (∀ a d : Y.model, c z (Complex.I • a) (Complex.I • d) = c z a d) ∧
        (∀ a : Y.model, a ≠ 0 → 0 < c z a (Complex.I • a)) ∧
        ∀ a d e : Y.model,
          (fderiv ℝ c z a) d e + (fderiv ℝ c z d) e a +
            (fderiv ℝ c z e) a d = 0

/-- A compatible atlas of a smooth bundle with complex fibers.
The equivalence `frame i s hs` is precisely the restriction of the
product chart to X_s, with its inverse and both holomorphy conditions. -/
structure IsotrivialAtlas (E : Type*) (B : Type*) (V : Type*)
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup B] [NormedSpace ℝ B]
    [NormedAddCommGroup V] [NormedSpace ℂ V]
    {X S : Type u} [TopologicalSpace X] [ChartedSpace E X]
    [TopologicalSpace S] [ChartedSpace B S]
    (f : X → S) [fiberCharts : ∀ s : S, ChartedSpace V (Atlas.Fiber f s)]
    (Y : ComplexManifold.{v}) (ι : Type*) where
  total_manifold : IsManifold 𝓘(ℝ,E) ∞ X
  base_manifold : IsManifold 𝓘(ℝ,B) ∞ S
  fiber_manifold : ∀ s : S, IsManifold 𝓘(ℂ,V) ∞ (Atlas.Fiber f s)
  U : ι → Set S
  open_U : ∀ i, IsOpen (U i)
  cover : ∀ s : S, ∃ i, s ∈ U i
  chart : ι → OpenPartialHomeomorph X (S × Y.carrier)
  source_eq : ∀ i, (chart i).source = {x : X | f x ∈ U i}
  target_eq : ∀ i, (chart i).target = {p : S × Y.carrier | p.1 ∈ U i}
  chart_smooth :
    letI : NormedSpace ℝ Y.model := NormedSpace.restrictScalars ℝ ℂ Y.model
    ∀ i, ContMDiffOn 𝓘(ℝ,E) (ModelWithCorners.prod 𝓘(ℝ,B) 𝓘(ℝ,Y.model))
      ∞ (chart i) (chart i).source
  inverse_smooth :
    letI : NormedSpace ℝ Y.model := NormedSpace.restrictScalars ℝ ℂ Y.model
    ∀ i, ContMDiffOn (ModelWithCorners.prod 𝓘(ℝ,B) 𝓘(ℝ,Y.model)) 𝓘(ℝ,E)
      ∞ (chart i).symm (chart i).target
  frame : (i : ι) → (s : S) → s ∈ U i → Atlas.Fiber f s ≃ Y.carrier
  frame_eq : ∀ (i : ι) (s : S) (hs : s ∈ U i) (x : Atlas.Fiber f s),
    chart i x.val = (s, frame i s hs x)
  hol : ∀ (i : ι) (s : S) (hs : s ∈ U i),
    MDifferentiable 𝓘(ℂ,V) 𝓘(ℂ,Y.model) (frame i s hs)
  invHol : ∀ (i : ι) (s : S) (hs : s ∈ U i),
    MDifferentiable 𝓘(ℂ,Y.model) 𝓘(ℂ,V) (frame i s hs).symm

variable {E : Type*} {B : Type*} {V : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup B] [NormedSpace ℝ B]
    [NormedAddCommGroup V] [NormedSpace ℂ V]
    {X S : Type u} [TopologicalSpace X] [ChartedSpace E X]
    [TopologicalSpace S] [ChartedSpace B S]
    {f : X → S} [fiberCharts : ∀ s : S, ChartedSpace V (Atlas.Fiber f s)]
    {Y : ComplexManifold.{v}} {ι : Type*}

/-- The changes of frame are already biholomorphic. The additional
condition defining a unitary atlas is g_ij* wY = wY on every overlap. -/
def UnitaryFor (A : IsotrivialAtlas E B V f Y ι)
    (wY : PairField Y.model Y.carrier) : Prop :=
  ∀ (i j : ι) (s : S) (hi : s ∈ A.U i) (hj : s ∈ A.U j),
    pairPull Y.model Y.model
      ((A.frame i s hi : Atlas.Fiber f s → Y.carrier) ∘
        ((A.frame j s hj).symm : Y.carrier → Atlas.Fiber f s)) wY = wY

/-- A vertical form is Kähler on each fiber in the biholomorphic frames.
Smoothness of its section of the relative tensor bundle is tested by
jointly smooth bilinear coefficients in the base and fiber coordinates.
The coefficient functions are only constrained on the chart domains. -/
def FiberwiseKahler (A : IsotrivialAtlas E B V f Y ι)
    (wX : (s : S) → PairField V (Atlas.Fiber f s)) : Prop :=
  letI : NormedSpace ℝ Y.model := NormedSpace.restrictScalars ℝ ℂ Y.model
  (∀ (i : ι) (s : S) (hs : s ∈ A.U i),
    KahlerInCharts Y (pairPull Y.model V (A.frame i s hs).symm (wX s))) ∧
  ∀ (i : ι) (a : S) (b : Y.carrier),
    ∃ c : B × Y.model → (Y.model →L[ℝ] Y.model →L[ℝ] ℝ),
      ∀ (s : S) (hs : s ∈ A.U i), s ∈ (chartAt B a).source →
        ∀ z : Y.model, z ∈ (chartAt Y.model b).target →
          ContDiffAt ℝ ∞ c ((chartAt B a) s, z) ∧
          ∀ r t : Y.model,
            pairPull Y.model Y.model (chartAt Y.model b).symm
              (pairPull Y.model V (A.frame i s hs).symm (wX s)) z r t =
                c ((chartAt B a) s, z) r t

private theorem fiberwise_of_pull (A : IsotrivialAtlas E B V f Y ι)
    (wY : PairField Y.model Y.carrier) (hY : KahlerInCharts Y wY)
    (wX : (s : S) → PairField V (Atlas.Fiber f s))
    (hX : ∀ (i : ι) (s : S) (hs : s ∈ A.U i),
      wX s = pairPull V Y.model (A.frame i s hs) wY) :
    FiberwiseKahler A wX := by
  letI : NormedSpace ℝ Y.model := NormedSpace.restrictScalars ℝ ℂ Y.model
  have hback (i : ι) (s : S) (hs : s ∈ A.U i) :
      pairPull Y.model V (A.frame i s hs).symm (wX s) = wY := by
    rw [hX i s hs]
    exact pairPull_cancel Y.model V (A.frame i s hs).symm
      (A.invHol i s hs) (A.hol i s hs) wY
  unfold FiberwiseKahler
  constructor
  · intro i s hs
    rw [hback i s hs]
    exact hY
  · intro i a b
    obtain ⟨c, hc⟩ := hY b
    -- The model coefficients depend only on the fiber coordinate.
    refine ⟨c ∘ (Prod.snd : B × Y.model → Y.model), ?_⟩
    intro s hs _ha z hz
    constructor
    · have hproj : ContDiffAt ℝ ∞ (Prod.snd : B × Y.model → Y.model)
          ((chartAt B a) s, z) := contDiff_snd.contDiffAt
      exact (hc z hz).1.comp ((chartAt B a) s, z) hproj
    · intro r t
      rw [hback i s hs]
      exact (hc z hz).2.1 r t

/-- Li–Sheng, Lemma 4.3. A unitary atlas determines a unique smooth
fiberwise Kähler metric with the prescribed pullback on every chart. -/
theorem existsUniqueFiberwiseKahler (A : IsotrivialAtlas E B V f Y ι)
    (wY : PairField Y.model Y.carrier) (hY : KahlerInCharts Y wY)
    (hu : UnitaryFor A wY) :
    ∃! wX : (s : S) → PairField V (Atlas.Fiber f s),
      FiberwiseKahler A wX ∧
        ∀ (i : ι) (s : S) (hs : s ∈ A.U i),
          wX s = pairPull V Y.model (A.frame i s hs) wY := by
  let pick : S → ι := fun s => Classical.choose (A.cover s)
  have hpick (s : S) : s ∈ A.U (pick s) := Classical.choose_spec (A.cover s)
  let wX : (s : S) → PairField V (Atlas.Fiber f s) := fun s =>
    pairPull V Y.model (A.frame (pick s) s (hpick s)) wY
  -- The transition isometry makes the chosen pullback independent of pick.
  have hr (i : ι) (s : S) (hs : s ∈ A.U i) :
      wX s = pairPull V Y.model (A.frame i s hs) wY :=
    invariant_pull V Y.model (A.frame (pick s) s (hpick s)) (A.frame i s hs)
      (A.hol (pick s) s (hpick s)) (A.hol i s hs) (A.invHol i s hs) wY
      (hu (pick s) i s (hpick s) hs)
  refine ⟨wX, ⟨fiberwise_of_pull A wY hY wX hr, hr⟩, ?_⟩
  intro w hw
  funext s
  exact hw.2 (pick s) s (hpick s)

end NzLean.RelativelyKahlerFibrations.Lemma43
