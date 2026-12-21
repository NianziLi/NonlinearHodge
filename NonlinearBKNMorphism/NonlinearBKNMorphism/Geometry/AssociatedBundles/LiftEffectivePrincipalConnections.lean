import NonlinearBKNMorphism.Geometry.AssociatedBundles.AdjointSheafAction
import NonlinearBKNMorphism.Geometry.ComplexBundles.UnderlyingRealManifold
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Prod

/-!
Li–Sheng, arXiv 2602.13838v3, Associated bundles, proof of Lemma 2.31,
source line 1009. This module proves the effective quotient step.

We use the smooth principal bundle and preferred tangent coordinates
of Lemma 2.28. Principal connections are smooth real local one-forms
satisfying the principal connection transformation law. The effective
atlas uses the images of the original principal frames. The quotient
submersion is presented by smooth local representatives.
-/

noncomputable section

open Filter Set TopologicalSpace NonlinearHodge NonlinearHodge.PaperGeometry
open NzLean.Arithmetic.AssociatedTau (SmoothPrincipal ComplexGroup HolAction)
open scoped Manifold ContDiff Topology Classical

set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6
set_option maxHeartbeats 2700000

namespace NzLean.DifferentialGeometry.LiftEffectivePrincipalConnections

universe u

local instance underlyingSpace (M : ComplexManifold.{u}) : NormedSpace ℝ M.model := by
  first
  | infer_instance
  | exact NormedSpace.restrictScalars ℝ ℂ M.model

local instance underlyingTower (M : ComplexManifold.{u}) : IsScalarTower ℝ ℂ M.model := by
  first
  | infer_instance
  | constructor
    intro r z v
    change (r • z) • v = (algebraMap ℝ ℂ r) • (z • v)
    rw [Algebra.smul_def r z, mul_smul]

abbrev RI (M : ComplexManifold.{u}) := 𝓘(ℝ,M.model)

attribute [local instance] Submersion.underlyingRealManifold

private theorem firstSmooth (M N : ComplexManifold.{u})
    [IsManifold (RI M) ∞ M.carrier] [IsManifold (RI N) ∞ N.carrier]
    (z : M.carrier × N.carrier) :
    ContMDiffAt ((RI M).prod (RI N)) (RI M) ∞
      (fun w : M.carrier × N.carrier => w.1) z :=
  contMDiff_fst z

private theorem secondSmooth (M N : ComplexManifold.{u})
    [IsManifold (RI M) ∞ M.carrier] [IsManifold (RI N) ∞ N.carrier]
    (z : M.carrier × N.carrier) :
    ContMDiffAt ((RI M).prod (RI N)) (RI N) ∞
      (fun w : M.carrier × N.carrier => w.2) z :=
  contMDiff_snd z

abbrev ProductSmooth (G : ComplexManifold.{u}) [Group G.carrier] : Prop :=
  ContMDiff ((RI G).prod (RI G)) (RI G) ∞
    (fun z : G.carrier × G.carrier => z.1 * z.2)

/-- The principal transition functions have convention σⱼ = σᵢ gᵢⱼ.
Multiplication regularity follows from the principal action. Indexing it
by a base point also permits the empty base. -/
structure TransitionAtlas (S G : ComplexManifold.{u}) [Group G.carrier] where
  dom : S.carrier → Set S.carrier
  opens : ∀ i, IsOpen (dom i)
  center : ∀ i, i ∈ dom i
  g : S.carrier → S.carrier → S.carrier → G.carrier
  smooth : ∀ i j s, s ∈ dom i → s ∈ dom j →
    ContMDiffAt (RI S) (RI G) ∞ (g i j) s
  diagonal : ∀ i s, s ∈ dom i → g i i s = 1
  cocycle : ∀ i j k s, s ∈ dom i → s ∈ dom j → s ∈ dom k →
    g i k s = g i j s * g j k s
  mulSmooth : S.carrier → ProductSmooth G

/-- Presentation of the smooth effective Lie group quotient G → G/N.
The quotient submersion is expressed by smooth local representatives
through its points. N is precisely the subgroup acting trivially on Y. -/
structure EffectiveQuotient (G H Y : ComplexManifold.{u})
    [Group G.carrier] [Group H.carrier] [MulAction G.carrier Y.carrier] where
  hom : G.carrier →* H.carrier
  kernel : ∀ g, hom g = 1 ↔ ∀ y : Y.carrier, g • y = y
  onto : Function.Surjective hom
  smooth : ContMDiff (RI G) (RI H) ∞ hom
  sectionAt : ∀ g : G.carrier, ∃ σ : H.carrier → G.carrier,
    σ (hom g) = g ∧ ContMDiffAt (RI H) (RI G) ∞ σ (hom g) ∧
    ∀ᶠ y in 𝓝 (hom g), hom (σ y) = y

section QuotientAtlas

variable {S G H Y : ComplexManifold.{u}}
  [Group G.carrier] [Group H.carrier] [MulAction G.carrier Y.carrier]
  [IsManifold (RI G) ∞ G.carrier] [IsManifold (RI H) ∞ H.carrier]

private theorem quotientMultiplication (q : EffectiveQuotient G H Y)
    (μ : ProductSmooth G) : ProductSmooth H := by
  intro z
  obtain ⟨a,ha⟩ := q.onto z.1
  obtain ⟨b,hb⟩ := q.onto z.2
  have hs := q.sectionAt a
  have ht := q.sectionAt b
  rw [ha] at hs
  rw [hb] at ht
  obtain ⟨s,_,hs,es⟩ := hs
  obtain ⟨t,_,ht,et⟩ := ht
  have h₁ := firstSmooth H H z
  have h₂ := secondSmooth H H z
  have h₃ := (hs.comp z h₁).prodMk (ht.comp z h₂)
  have h₄ := (μ (s z.1,t z.2)).comp z h₃
  have h₅ := (q.smooth (s z.1 * t z.2)).comp z h₄
  apply h₅.congr_of_eventuallyEq
  filter_upwards [h₁.continuousAt.eventually es, h₂.continuousAt.eventually et]
    with w hw₁ hw₂
  change w.1 * w.2 = q.hom (s w.1 * t w.2)
  rw [map_mul, hw₁, hw₂]

/-- The principal quotient in the images of the original frames. -/
def quotientAtlas (T : TransitionAtlas S G) (q : EffectiveQuotient G H Y) :
    TransitionAtlas S H where
  dom := T.dom
  opens := T.opens
  center := T.center
  g i j s := q.hom (T.g i j s)
  smooth := by
    intro i j s hi hj
    have h := (q.smooth (T.g i j s)).comp s (T.smooth i j s hi hj)
    exact h
  diagonal := by
    intro i s hs
    rw [T.diagonal i s hs, map_one]
  cocycle := by
    intro i j k s hi hj hk
    rw [T.cocycle i j k s hi hj hk, map_mul]
  mulSmooth s := quotientMultiplication q (T.mulSmooth s)

end QuotientAtlas

section PrincipalAtlas

variable {S G : ComplexManifold.{u}} [Group G.carrier]
  [IsManifold (RI S) ∞ S.carrier] [IsManifold (RI G) ∞ G.carrier]
  {E P : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace P] [ChartedSpace E P]
  (D : SmoothPrincipal S G E P)

include D

private theorem inSource (i : S.carrier) (p : P)
    (hp : D.projection p ∈ (D.triv i).baseSet) : p ∈ (D.triv i).source := by
  rw [(D.triv i).source_eq]
  exact hp

private theorem inTarget (i s : S.carrier) (hs : s ∈ (D.triv i).baseSet)
    (a : G.carrier) : (s,a) ∈ (D.triv i).target := by
  rw [(D.triv i).target_eq]
  exact ⟨hs, mem_univ a⟩

private theorem firstLabel (i : S.carrier) (p : P) (hp : p ∈ (D.triv i).source) :
    ((D.triv i) p).1 = D.projection p :=
  (D.triv i).proj_toFun p hp

private def framePoint (i s : S.carrier) (a : G.carrier) : P :=
  (D.triv i).toOpenPartialHomeomorph.symm (s,a)

private theorem framePair (i s : S.carrier) (hs : s ∈ (D.triv i).baseSet)
    (a : G.carrier) : (D.triv i) (framePoint D i s a) = (s,a) :=
  (D.triv i).toOpenPartialHomeomorph.right_inv (inTarget D i s hs a)

private theorem frameProjection (i s : S.carrier) (hs : s ∈ (D.triv i).baseSet)
    (a : G.carrier) : D.projection (framePoint D i s a) = s := by
  have hp : framePoint D i s a ∈ (D.triv i).source :=
    (D.triv i).toOpenPartialHomeomorph.map_target (inTarget D i s hs a)
  exact (firstLabel D i _ hp).symm.trans
    (congrArg Prod.fst (framePair D i s hs a))

private theorem frameIn (i j s : S.carrier) (hi : s ∈ (D.triv i).baseSet)
    (hj : s ∈ (D.triv j).baseSet) (a : G.carrier) :
    framePoint D j s a ∈ (D.triv i).source := by
  apply inSource D
  rw [frameProjection D j s hj a]
  exact hi

private theorem reconstruct (i : S.carrier) (p : P)
    (hi : D.projection p ∈ (D.triv i).baseSet) :
    D.right (framePoint D i (D.projection p) 1) ((D.triv i) p).2 = p := by
  let s := D.projection p
  let a := ((D.triv i) p).2
  have hp := inSource D i p hi
  have hf := frameIn D i i s hi hi 1
  have hr : D.right (framePoint D i s 1) a ∈ (D.triv i).source := by
    apply inSource D
    rw [D.over, frameProjection D i s hi]
    exact hi
  apply (D.triv i).toOpenPartialHomeomorph.injOn hr hp
  change (D.triv i) (D.right (framePoint D i s 1) a) = (D.triv i) p
  apply Prod.ext
  · rw [firstLabel D i _ hr, firstLabel D i _ hp, D.over,
      frameProjection D i s hi]
  · change ((D.triv i) (D.right (framePoint D i s 1) a)).2 = a
    rw [D.label i _ hf, framePair D i s hi]
    exact one_mul a

private def transition (i j s : S.carrier) : G.carrier :=
  ((D.triv i) (framePoint D j s 1)).2

private theorem frameChange (i j s : S.carrier) (hi : s ∈ (D.triv i).baseSet)
    (hj : s ∈ (D.triv j).baseSet) :
    D.right (framePoint D i s 1) (transition D i j s) = framePoint D j s 1 := by
  have h := reconstruct D i (framePoint D j s 1) (by
    rw [frameProjection D j s hj]
    exact hi)
  rw [frameProjection D j s hj] at h
  exact h

/-- In a principal product chart the right action is multiplication. -/
private theorem multiplicationFromBundle (s : S.carrier) : ProductSmooth G := by
  letI : IsManifold 𝓘(ℝ,E) ∞ P := D.manifold
  let a : G.carrier → P := framePoint D s s
  have hs := D.covers s
  have hf (g : G.carrier) : a g ∈ (D.triv s).source :=
    frameIn D s s s hs hs g
  have he : (fun z : G.carrier × G.carrier => z.1 * z.2) =
      (fun z => ((D.triv s) (D.right (a z.1) z.2)).2) := by
    funext z
    have ha : ((D.triv s) (a z.1)).2 = z.1 :=
      congrArg Prod.snd (framePair D s s hs z.1)
    rw [D.label s _ (hf z.1), ha]
  unfold ProductSmooth
  rw [he]
  intro z
  have h₁ := firstSmooth G G z
  have h₂ := secondSmooth G G z
  have hc : ContMDiffAt ((RI G).prod (RI G)) (RI S) ∞
      (fun _ : G.carrier × G.carrier => s) z := contMDiffAt_const
  have hu : ContMDiffAt ((RI G).prod (RI G)) 𝓘(ℝ,E) ∞
      (fun w : G.carrier × G.carrier => a w.1) z :=
    (D.inverse s (s,z.1) (inTarget D s s hs z.1)).comp z (hc.prodMk h₁)
  have hv := (D.rightSmooth (a z.1,z.2)).comp z (hu.prodMk h₂)
  have hm : D.right (a z.1) z.2 ∈ (D.triv s).source := by
    apply inSource D
    rw [D.over]
    change D.projection (framePoint D s s z.1) ∈ (D.triv s).baseSet
    rw [frameProjection D s s hs]
    exact hs
  have hw := (D.forward s _ hm).comp z hv
  exact (secondSmooth S G ((D.triv s) (D.right (a z.1) z.2))).comp z hw

/-- The given smooth principal bundle in its equivariant product atlas. -/
def atlasOf : TransitionAtlas S G where
  dom i := (D.triv i).baseSet
  opens i := (D.triv i).open_baseSet
  center := D.covers
  g := transition D
  smooth := by
    intro i j s hi hj
    letI : IsManifold 𝓘(ℝ,E) ∞ P := D.manifold
    have hid : ContMDiffAt (RI S) (RI S) ∞ (id : S.carrier → S.carrier) s :=
      contMDiff_id s
    have hc : ContMDiffAt (RI S) (RI G) ∞
        (fun _ : S.carrier => (1 : G.carrier)) s := contMDiffAt_const
    have h₁ := (D.inverse j (s,1) (inTarget D j s hj 1)).comp s (hid.prodMk hc)
    have h₂ := (D.forward i _ (frameIn D i j s hi hj 1)).comp s h₁
    exact (secondSmooth S G ((D.triv i) (framePoint D j s 1))).comp s h₂
  diagonal := by
    intro i s hi
    exact congrArg Prod.snd (framePair D i s hi 1)
  cocycle := by
    intro i j k s hi hj hk
    have h := D.label i _ (frameIn D i j s hi hj 1) (transition D j k s)
    rw [frameChange D j k s hj hk] at h
    exact h
  mulSmooth := multiplicationFromBundle D

variable {H Y : ComplexManifold.{u}} [Group H.carrier]
  [MulAction G.carrier Y.carrier] [IsManifold (RI H) ∞ H.carrier]

/-- Quotient coordinates of a point of P have the transition functions
of the effective atlas. -/
theorem quotientLabel (q : EffectiveQuotient G H Y) (i j : S.carrier) (p : P)
    (hi : D.projection p ∈ (D.triv i).baseSet)
    (hj : D.projection p ∈ (D.triv j).baseSet) :
    q.hom ((D.triv i) p).2 =
      (quotientAtlas (atlasOf D) q).g i j (D.projection p) * q.hom ((D.triv j) p).2 := by
  have h := D.label i _ (frameIn D i j (D.projection p) hi hj 1) ((D.triv j) p).2
  rw [reconstruct D j p hj] at h
  exact (congrArg (fun a => q.hom a) h).trans (map_mul q.hom _ _)

/-- Each effective fiber coordinate has a representative in P. -/
theorem quotientLabelSurjective (q : EffectiveQuotient G H Y) (i s : S.carrier)
    (hs : s ∈ (D.triv i).baseSet) (a : H.carrier) :
    ∃ p : P, D.projection p = s ∧ q.hom ((D.triv i) p).2 = a := by
  obtain ⟨g,hg⟩ := q.onto a
  refine ⟨framePoint D i s g, frameProjection D i s hs g, ?_⟩
  rw [framePair D i s hs g]
  exact hg

/-- The subgroup collapsed by a quotient coordinate is the action kernel. -/
theorem quotientLabelKernel (q : EffectiveQuotient G H Y) (i : S.carrier) (p : P)
    (hp : p ∈ (D.triv i).source) (g : G.carrier) :
    q.hom ((D.triv i) (D.right p g)).2 = q.hom ((D.triv i) p).2 ↔
      ∀ y : Y.carrier, g • y = y := by
  rw [D.label i p hp, map_mul, ← q.kernel g]
  constructor
  · intro h
    exact mul_left_cancel (h.trans (mul_one _).symm)
  · intro h
    rw [h, mul_one]

end PrincipalAtlas

private theorem chartOn (M : ComplexManifold.{u})
    [IsManifold (RI M) ∞ M.carrier] (a : M.carrier) :
    ContMDiffOn (RI M) (RI M) ∞ (chartAt M.model a) (chartAt M.model a).source := by
  apply contMDiffOn_chart

private theorem chartInverseOn (M : ComplexManifold.{u})
    [IsManifold (RI M) ∞ M.carrier] (a : M.carrier) :
    ContMDiffOn (RI M) (RI M) ∞ (chartAt M.model a).symm (chartAt M.model a).target := by
  apply contMDiffOn_chart_symm

section IdentityCoordinates

variable (G : ComplexManifold.{u}) [Group G.carrier]

abbrev chi := NzLean.Arithmetic.AssociatedTau.frame G (1 : G.carrier)

abbrev origin := NzLean.Arithmetic.AssociatedTau.center G (1 : G.carrier)

private theorem oneSource : (1 : G.carrier) ∈ (chi G).source :=
  NzLean.Arithmetic.AssociatedTau.here G 1

private theorem originTarget : origin G ∈ (chi G).target :=
  (chi G).map_source (oneSource G)

private theorem backOrigin : (chi G).symm (origin G) = 1 :=
  NzLean.Arithmetic.AssociatedTau.back_center G 1

variable [IsManifold (RI G) ∞ G.carrier]

private theorem chartForward : ContMDiffAt (RI G) (RI G) ∞ (chi G) (1 : G.carrier) :=
  (chartOn G 1).contMDiffAt ((chi G).open_source.mem_nhds (oneSource G))

private theorem chartBackward :
    ContMDiffAt (RI G) (RI G) ∞ (chi G).symm (origin G) :=
  (chartInverseOn G 1).contMDiffAt ((chi G).open_target.mem_nhds (originTarget G))

end IdentityCoordinates

section CoordinateMaps

variable (G H : ComplexManifold.{u}) [Group G.carrier] [Group H.carrier]

def coordinates (f : G.carrier → H.carrier) : G.model → H.model :=
  NzLean.Arithmetic.AssociatedTau.coord G H 1 1 f

private theorem coordinatesOrigin (f : G.carrier → H.carrier) (h : f 1 = 1) :
    coordinates G H f (origin G) = origin H := by
  change chi H (f ((chi G).symm (origin G))) = chi H 1
  rw [backOrigin, h]

variable [IsManifold (RI G) ∞ G.carrier] [IsManifold (RI H) ∞ H.carrier]

private theorem coordinatesFacts (f : G.carrier → H.carrier) (h : f 1 = 1)
    (hf : ContMDiffAt (RI G) (RI H) ∞ f 1) :
    ContDiffAt ℝ ∞ (coordinates G H f) (origin G) ∧
      ∀ᶠ z in 𝓝 (origin G),
        (chi H).symm (coordinates G H f z) = f ((chi G).symm z) := by
  have hf' : ContMDiffAt (RI G) (RI H) ∞ f ((chi G).symm (origin G)) := by
    rw [backOrigin]
    exact hf
  have hb := hf'.comp (origin G) (chartBackward G)
  have hc : ContMDiffAt (RI H) (RI H) ∞ (chi H) (f ((chi G).symm (origin G))) := by
    rw [backOrigin, h]
    exact chartForward H
  constructor
  · have hd : ContMDiffAt (RI G) (RI H) ∞
        ((chi H) ∘ (f ∘ (chi G).symm)) (origin G) :=
      hc.comp (origin G) hb
    have hcoord : ContDiffAt ℝ ∞
        ((chi H) ∘ (f ∘ (chi G).symm)) (origin G) :=
      contMDiffAt_iff_contDiffAt.mp hd
    exact hcoord
  · have hn : ∀ᶠ y in 𝓝 (f ((chi G).symm (origin G))), y ∈ (chi H).source := by
      rw [backOrigin, h]
      exact (chi H).open_source.mem_nhds (oneSource H)
    filter_upwards [hb.continuousAt.eventually hn] with z hz
    exact (chi H).left_inv hz

end CoordinateMaps

section QuotientDifferential

variable {G H Y : ComplexManifold.{u}} [Group G.carrier] [Group H.carrier]
  [MulAction G.carrier Y.carrier]

/-- The quotient differential in the tangent models at the identities.
H.model represents the underlying real space of the quotient Lie algebra. -/
def dQ (q : EffectiveQuotient G H Y) : G.model →L[ℝ] H.model :=
  fderiv ℝ (coordinates G H q.hom) (origin G)

variable [IsManifold (RI G) ∞ G.carrier] [IsManifold (RI H) ∞ H.carrier]

/-- Differentiating a local representative through 1 produces the linear
right inverse used to lift local effective connection forms. -/
theorem differentialSplit (q : EffectiveQuotient G H Y) :
    ∃ r : H.model →L[ℝ] G.model, ∀ v, dQ q (r v) = v := by
  have hs := q.sectionAt (1 : G.carrier)
  rw [map_one] at hs
  obtain ⟨σ,hσ₀,hσ,eσ⟩ := hs
  let F := coordinates G H q.hom
  let K := coordinates H G σ
  have hF := coordinatesFacts G H q.hom (map_one q.hom) (q.smooth 1)
  have hK := coordinatesFacts H G σ hσ₀ hσ
  have h₀ : K (origin H) = origin G := coordinatesOrigin H G σ hσ₀
  have he : ∀ᶠ z in 𝓝 (origin H),
      q.hom (σ ((chi H).symm z)) = (chi H).symm z := by
    have ht : ∀ᶠ y in 𝓝 ((chi H).symm (origin H)), q.hom (σ y) = y := by
      rw [backOrigin]
      exact eσ
    exact (chartBackward H).continuousAt.eventually ht
  have eq : F ∘ K =ᶠ[𝓝 (origin H)] (id : H.model → H.model) := by
    filter_upwards [hK.2, he, (chi H).open_target.mem_nhds (originTarget H)]
      with z hz hez ht
    change chi H (q.hom ((chi G).symm (coordinates H G σ z))) = z
    rw [hz, hez]
    exact (chi H).right_inv ht
  have hf : DifferentiableAt ℝ F (K (origin H)) := by
    rw [h₀]
    exact hF.1.differentiableAt (by simp)
  have hk : DifferentiableAt ℝ K (origin H) := hK.1.differentiableAt (by simp)
  have hid : HasFDerivAt (id : H.model → H.model)
      (ContinuousLinearMap.id ℝ H.model) (origin H) := by
    apply hasFDerivAt_id
  have hd := (hf.hasFDerivAt.comp (origin H) hk.hasFDerivAt).unique
    (hid.congr_of_eventuallyEq eq)
  rw [h₀] at hd
  refine ⟨fderiv ℝ K (origin H), fun v => ?_⟩
  exact congrArg (fun L : H.model →L[ℝ] H.model => L v) hd

end QuotientDifferential

section ProductDerivatives

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

private theorem fstDerivative (z : V × W) :
    HasFDerivAt (fun w : V × W => w.1) (ContinuousLinearMap.fst ℝ V W) z :=
  (ContinuousLinearMap.fst ℝ V W).hasFDerivAt

private theorem sndDerivative (z : V × W) :
    HasFDerivAt (fun w : V × W => w.2) (ContinuousLinearMap.snd ℝ V W) z :=
  (ContinuousLinearMap.snd ℝ V W).hasFDerivAt

/-- The two inclusions into a product recover its partial derivatives.
The chain rules are taken at the explicitly specified image points. -/
private theorem derivativeFromSlices (F : V × W → W) (x : V) (y : W)
    (h : DifferentiableAt ℝ F (x,y)) (v : V) (b : W) :
    fderiv ℝ F (x,y) (v,b) =
      fderiv ℝ (fun t : W => F (x,t)) y b +
      fderiv ℝ (fun t : V => F (t,y)) x v := by
  let i : W → V × W := fun t => (x,t)
  let j : V → V × W := fun t => (t,y)
  let Li : W →L[ℝ] V × W :=
    (0 : W →L[ℝ] V).prod (ContinuousLinearMap.id ℝ W)
  let Lj : V →L[ℝ] V × W :=
    (ContinuousLinearMap.id ℝ V).prod (0 : V →L[ℝ] W)
  have hi : HasFDerivAt i Li y := by
    have hc : HasFDerivAt (fun _ : W => x) (0 : W →L[ℝ] V) y := by
      apply hasFDerivAt_const
    have hid : HasFDerivAt (id : W → W) (ContinuousLinearMap.id ℝ W) y := by
      apply hasFDerivAt_id
    exact hc.prodMk hid
  have hj : HasFDerivAt j Lj x := by
    have hid : HasFDerivAt (id : V → V) (ContinuousLinearMap.id ℝ V) x := by
      apply hasFDerivAt_id
    have hc : HasFDerivAt (fun _ : V => y) (0 : V →L[ℝ] W) x := by
      apply hasFDerivAt_const
    exact hid.prodMk hc
  have hFi : HasFDerivAt F (fderiv ℝ F (x,y)) (i y) := h.hasFDerivAt
  have hFj : HasFDerivAt F (fderiv ℝ F (x,y)) (j x) := h.hasFDerivAt
  have di := (hFi.comp y hi).fderiv
  have dj := (hFj.comp x hj).fderiv
  change fderiv ℝ F (x,y) (v,b) =
    fderiv ℝ (F ∘ i) y b + fderiv ℝ (F ∘ j) x v
  rw [di, dj]
  change fderiv ℝ F (x,y) (v,b) =
    fderiv ℝ F (x,y) (0,b) + fderiv ℝ F (x,y) (v,0)
  rw [← map_add]
  simp only [Prod.mk_add_mk, zero_add, add_zero]

private theorem graphSmooth {a : V → (V →L[ℝ] W)} {x : V}
    (ha : ContDiffAt ℝ ∞ a x) :
    ContDiffAt ℝ ∞ (fun y => (ContinuousLinearMap.id ℝ V).prod (a y)) x := by
  let L : V →L[ℝ] V × W :=
    (ContinuousLinearMap.id ℝ V).prod (0 : V →L[ℝ] W)
  let J : W →L[ℝ] V × W :=
    (0 : W →L[ℝ] V).prod (ContinuousLinearMap.id ℝ W)
  have hL : ContDiffAt ℝ ∞ (fun _ : V => L) x := contDiffAt_const
  have hJ : ContDiffAt ℝ ∞ (fun _ : V => J) x := contDiffAt_const
  apply (hL.add (hJ.clm_comp ha)).congr_of_eventuallyEq
  apply Eventually.of_forall
  intro y
  apply ContinuousLinearMap.ext
  intro v
  change (v,a y v) = (v,(0 : W)) + ((0 : V),a y v)
  simp only [Prod.mk_add_mk, zero_add, add_zero]

end ProductDerivatives

section GaugeDifferential

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- In identity coordinates this is g(x)⁻¹ k g(y). Its two partial
differentials are the adjoint action and the Maurer–Cartan term. -/
def gaugeRaw (G : ComplexManifold.{u}) [Group G.carrier]
    (g : V → G.carrier) (x : V) (z : V × G.model) : G.carrier :=
  (g x)⁻¹ * (chi G).symm z.2 * g z.1

def gauge (G : ComplexManifold.{u}) [Group G.carrier]
    (g : V → G.carrier) (x : V) (z : V × G.model) : G.model :=
  chi G (gaugeRaw G g x z)

def gaugeJet (G : ComplexManifold.{u}) [Group G.carrier]
    (g : V → G.carrier) (x : V) : V × G.model →L[ℝ] G.model :=
  fderiv ℝ (gauge G g x) (x,origin G)

private theorem rawCenter (G : ComplexManifold.{u}) [Group G.carrier]
    (g : V → G.carrier) (x : V) : gaugeRaw G g x (x,origin G) = 1 := by
  simp [gaugeRaw, backOrigin]

private theorem gaugeCenter (G : ComplexManifold.{u}) [Group G.carrier]
    (g : V → G.carrier) (x : V) : gauge G g x (x,origin G) = origin G :=
  congrArg (fun k => chi G k) (rawCenter G g x)

variable {G : ComplexManifold.{u}} [Group G.carrier]
  [IsManifold (RI G) ∞ G.carrier]

private theorem gaugeFacts (μ : ProductSmooth G) {g : V → G.carrier} {x : V}
    (hg : ContMDiffAt 𝓘(ℝ,V) (RI G) ∞ g x) :
    DifferentiableAt ℝ (gauge G g x) (x,origin G) ∧
      ∀ᶠ z in 𝓝 (x,origin G), (chi G).symm (gauge G g x z) = gaugeRaw G g x z := by
  have h₁ : ContMDiffAt 𝓘(ℝ,V × G.model) 𝓘(ℝ,V) ∞
      (fun z : V × G.model => z.1) (x,origin G) :=
    contMDiffAt_iff_contDiffAt.mpr (by fun_prop)
  have h₂ : ContMDiffAt 𝓘(ℝ,V × G.model) (RI G) ∞
      (fun z : V × G.model => z.2) (x,origin G) :=
    contMDiffAt_iff_contDiffAt.mpr (by fun_prop)
  have hc : ContMDiffAt 𝓘(ℝ,V × G.model) (RI G) ∞
      (fun _ : V × G.model => (g x)⁻¹) (x,origin G) := contMDiffAt_const
  have hb := (chartBackward G).comp (x,origin G) h₂
  have hm := (μ _).comp (x,origin G) (hc.prodMk hb)
  have hr : ContMDiffAt 𝓘(ℝ,V × G.model) (RI G) ∞
      (gaugeRaw G g x) (x,origin G) :=
    (μ _).comp (x,origin G) (hm.prodMk (hg.comp (x,origin G) h₁))
  have hf : ContMDiffAt (RI G) (RI G) ∞ (chi G) (gaugeRaw G g x (x,origin G)) := by
    rw [rawCenter]
    exact chartForward G
  have hd : ContDiffAt ℝ ∞ (gauge G g x) (x,origin G) :=
    contMDiffAt_iff_contDiffAt.mp (hf.comp _ hr)
  refine ⟨hd.differentiableAt (by simp), ?_⟩
  have hn : ∀ᶠ k in 𝓝 (gaugeRaw G g x (x,origin G)), k ∈ (chi G).source := by
    rw [rawCenter]
    exact (chi G).open_source.mem_nhds (oneSource G)
  filter_upwards [hr.continuousAt.eventually hn] with z hz
  exact (chi G).left_inv hz

/-- The usual transformation law with both terms written as derivatives. -/
theorem gaugeJetParts (μ : ProductSmooth G) {g : V → G.carrier} {x : V}
    (hg : ContMDiffAt 𝓘(ℝ,V) (RI G) ∞ g x) (v : V) (b : G.model) :
    gaugeJet G g x (v,b) =
      fderiv ℝ (fun z : G.model => chi G ((g x)⁻¹ * (chi G).symm z * g x))
        (origin G) b +
      fderiv ℝ (fun y : V => chi G ((g x)⁻¹ * g y)) x v := by
  have h := derivativeFromSlices (gauge G g x) x (origin G)
    (gaugeFacts μ hg).1 v b
  have he : (fun y : V => gauge G g x (y,origin G)) =
      (fun y : V => chi G ((g x)⁻¹ * g y)) := by
    funext y
    change chi G ((g x)⁻¹ * (chi G).symm (origin G) * g y) =
      chi G ((g x)⁻¹ * g y)
    rw [backOrigin, mul_one]
  rw [he] at h
  exact h

/-- Smooth dependence of the gauge differential on the base variable.
The partial derivative is obtained by composing the full derivative
with the inclusion of the last two coordinates. -/
private theorem gaugeJetSmooth (μ : ProductSmooth G) {g : V → G.carrier} {x : V}
    (hg : ∀ᶠ y in 𝓝 x, ContMDiffAt 𝓘(ℝ,V) (RI G) ∞ g y ∧
      ContMDiffAt 𝓘(ℝ,V) (RI G) ∞ (fun t => (g t)⁻¹) y) :
    ContDiffAt ℝ ∞ (gaugeJet G g) x := by
  let F : V × (V × G.model) → G.model := fun z => gauge G g z.1 z.2
  let d : V → V × (V × G.model) := fun y => (y,y,origin G)
  have hF : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ F (d y) := by
    filter_upwards [hg] with y hy
    have h₁ : ContMDiffAt 𝓘(ℝ,V × (V × G.model)) 𝓘(ℝ,V) ∞
        (fun z : V × (V × G.model) => z.1) (d y) :=
      contMDiffAt_iff_contDiffAt.mpr (by fun_prop)
    have h₂ : ContMDiffAt 𝓘(ℝ,V × (V × G.model)) 𝓘(ℝ,V) ∞
        (fun z : V × (V × G.model) => z.2.1) (d y) :=
      contMDiffAt_iff_contDiffAt.mpr (by fun_prop)
    have h₃ : ContMDiffAt 𝓘(ℝ,V × (V × G.model)) (RI G) ∞
        (fun z : V × (V × G.model) => z.2.2) (d y) :=
      contMDiffAt_iff_contDiffAt.mpr (by fun_prop)
    have ha := hy.2.comp (d y) h₁
    have hb := (chartBackward G).comp (d y) h₃
    have hc := hy.1.comp (d y) h₂
    have hm := (μ _).comp (d y) (ha.prodMk hb)
    have hr : ContMDiffAt 𝓘(ℝ,V × (V × G.model)) (RI G) ∞
        (fun z : V × (V × G.model) => gaugeRaw G g z.1 z.2) (d y) :=
      (μ _).comp (d y) (hm.prodMk hc)
    have hf : ContMDiffAt (RI G) (RI G) ∞ (chi G)
        (gaugeRaw G g y (y,origin G)) := by
      rw [rawCenter]
      exact chartForward G
    exact contMDiffAt_iff_contDiffAt.mp (hf.comp (d y) hr)
  have hD : ContDiffAt ℝ ∞ (fderiv ℝ F) (d x) :=
    hF.self_of_nhds.fderiv_right (by simp)
  let J : (V × G.model) →L[ℝ] V × (V × G.model) :=
    (0 : (V × G.model) →L[ℝ] V).prod (ContinuousLinearMap.id ℝ (V × G.model))
  have hd : ContDiffAt ℝ ∞ d x := by
    unfold d
    fun_prop
  have hJ : ContDiffAt ℝ ∞ (fun _ : V => J) x := contDiffAt_const
  apply ((hD.comp x hd).clm_comp hJ).congr_of_eventuallyEq
  filter_upwards [hF] with y hy
  have hc : HasFDerivAt (fun _ : V × G.model => y)
      (0 : (V × G.model) →L[ℝ] V) (y,origin G) := by
    apply hasFDerivAt_const
  have hi : HasFDerivAt (id : V × G.model → V × G.model)
      (ContinuousLinearMap.id ℝ (V × G.model)) (y,origin G) := by
    apply hasFDerivAt_id
  exact ((hy.differentiableAt (by simp)).hasFDerivAt.comp
    (y,origin G) (hc.prodMk hi)).fderiv

/-- Successive gauge transformations compose by the group cocycle law. -/
private theorem gaugeJetChain (μ : ProductSmooth G)
    {f g k : V → G.carrier} {x : V}
    (hf : ContMDiffAt 𝓘(ℝ,V) (RI G) ∞ f x)
    (hg : ContMDiffAt 𝓘(ℝ,V) (RI G) ∞ g x)
    (he : ∀ᶠ y in 𝓝 x, k y = f y * g y) (v : V) (b : G.model) :
    gaugeJet G k x (v,b) = gaugeJet G g x (v,gaugeJet G f x (v,b)) := by
  let a := (x,origin G)
  let m : V × G.model → V × G.model := fun z => (z.1,gauge G f x z)
  have hF := gaugeFacts μ hf
  have hm : HasFDerivAt m
      ((ContinuousLinearMap.fst ℝ V G.model).prod (gaugeJet G f x)) a :=
    (fstDerivative a).prodMk hF.1.hasFDerivAt
  have h₀ : m a = a := Prod.ext rfl (gaugeCenter G f x)
  have hd : DifferentiableAt ℝ (gauge G g x) (m a) := by
    rw [h₀]
    exact (gaugeFacts μ hg).1
  have hp : ContinuousAt (fun z : V × G.model => z.1) a :=
    continuous_fst.continuousAt
  have eq : gauge G k x =ᶠ[𝓝 a] gauge G g x ∘ m := by
    filter_upwards [hF.2, hp.eventually he] with z hz hzk
    change chi G ((k x)⁻¹ * (chi G).symm z.2 * k z.1) =
      chi G ((g x)⁻¹ * (chi G).symm (gauge G f x z) * g z.1)
    rw [hz, he.self_of_nhds, hzk, mul_inv_rev]
    simp only [gaugeRaw, mul_assoc]
  have e := ((hd.hasFDerivAt.comp a hm).congr_of_eventuallyEq eq).fderiv
  rw [h₀] at e
  exact congrArg (fun L : (V × G.model) →L[ℝ] G.model => L (v,b)) e

/-- Pullback of the transformation law under a base parametrization. -/
private theorem gaugeJetPull (μ : ProductSmooth G)
    {g k : V → G.carrier} {x : V} {f : V → V}
    (hg : ContMDiffAt 𝓘(ℝ,V) (RI G) ∞ g (f x))
    (hf : ContDiffAt ℝ ∞ f x)
    (he : ∀ᶠ y in 𝓝 x, k y = g (f y)) (v : V) (b : G.model) :
    gaugeJet G k x (v,b) = gaugeJet G g (f x) (fderiv ℝ f x v,b) := by
  let a := (x,origin G)
  let m : V × G.model → V × G.model := fun z => (f z.1,z.2)
  have hm : HasFDerivAt m
      (((fderiv ℝ f x).comp (ContinuousLinearMap.fst ℝ V G.model)).prod
        (ContinuousLinearMap.snd ℝ V G.model)) a :=
    ((hf.differentiableAt (by simp)).hasFDerivAt.comp a (fstDerivative a)).prodMk
      (sndDerivative a)
  have hd : DifferentiableAt ℝ (gauge G g (f x)) (m a) := (gaugeFacts μ hg).1
  have hp : ContinuousAt (fun z : V × G.model => z.1) a :=
    continuous_fst.continuousAt
  have eq : gauge G k x =ᶠ[𝓝 a] gauge G g (f x) ∘ m := by
    filter_upwards [hp.eventually he] with z hz
    change chi G ((k x)⁻¹ * (chi G).symm z.2 * k z.1) =
      chi G ((g (f x))⁻¹ * (chi G).symm z.2 * g (f z.1))
    rw [he.self_of_nhds, hz]
  have e := ((hd.hasFDerivAt.comp a hm).congr_of_eventuallyEq eq).fderiv
  exact congrArg (fun L : (V × G.model) →L[ℝ] G.model => L (v,b)) e

variable {H Y : ComplexManifold.{u}} [Group H.carrier]
  [MulAction G.carrier Y.carrier] [IsManifold (RI H) ∞ H.carrier]

/-- Differentiating the homomorphism identity intertwines simultaneously
the adjoint and Maurer–Cartan terms of the transformation law. -/
theorem gaugeJetProject (q : EffectiveQuotient G H Y) (μ : ProductSmooth G)
    {g : V → G.carrier} {x : V}
    (hg : ContMDiffAt 𝓘(ℝ,V) (RI G) ∞ g x) (v : V) (b : G.model) :
    dQ q (gaugeJet G g x (v,b)) =
      gaugeJet H (fun y => q.hom (g y)) x (v,dQ q b) := by
  let a := (x,origin G)
  let c := (x,origin H)
  let U := coordinates G H q.hom
  let h : V → H.carrier := fun y => q.hom (g y)
  let m : V × G.model → V × H.model := fun z => (z.1,U z.2)
  have hU := coordinatesFacts G H q.hom (map_one q.hom) (q.smooth 1)
  have hu : HasFDerivAt U (dQ q) (origin G) :=
    (hU.1.differentiableAt (by simp)).hasFDerivAt
  have hm : HasFDerivAt m
      ((ContinuousLinearMap.fst ℝ V G.model).prod
        ((dQ q).comp (ContinuousLinearMap.snd ℝ V G.model))) a :=
    (fstDerivative a).prodMk (hu.comp a (sndDerivative a))
  have h₀ : m a = c := Prod.ext rfl (coordinatesOrigin G H q.hom (map_one q.hom))
  have hG := gaugeFacts μ hg
  have hh : ContMDiffAt 𝓘(ℝ,V) (RI H) ∞ h x := (q.smooth (g x)).comp x hg
  have hH : DifferentiableAt ℝ (gauge H h x) (m a) := by
    rw [h₀]
    exact (gaugeFacts (quotientMultiplication q μ) hh).1
  have hc : gauge G g x a = origin G := gaugeCenter G g x
  have hL : DifferentiableAt ℝ U (gauge G g x a) := by
    rw [hc]
    exact hu.differentiableAt
  have hp : ContinuousAt (fun z : V × G.model => z.2) a :=
    continuous_snd.continuousAt
  have eq : U ∘ gauge G g x =ᶠ[𝓝 a] gauge H h x ∘ m := by
    filter_upwards [hG.2, hp.eventually hU.2] with z hz hz'
    change chi H (q.hom ((chi G).symm (gauge G g x z))) =
      chi H ((q.hom (g x))⁻¹ * (chi H).symm (coordinates G H q.hom z.2) *
        q.hom (g z.1))
    rw [hz, hz']
    simp only [gaugeRaw, map_mul, map_inv]
  have el := hL.hasFDerivAt.comp a hG.1.hasFDerivAt
  have er := (hH.hasFDerivAt.comp a hm).congr_of_eventuallyEq eq
  have e := el.unique er
  rw [hc, h₀] at e
  exact congrArg (fun L : (V × G.model) →L[ℝ] H.model => L (v,b)) e

end GaugeDifferential

/-! Local one-forms are expressed by pullbacks to smooth parametrizations
of open subsets of the model. Every inverse base chart is such a
parametrization. Compatibility with smooth reparametrization gives the
coordinate transformation rule on the base. -/

structure Plot (S : ComplexManifold.{u}) where
  domain : Set S.model
  opens : IsOpen domain
  val : S.model → S.carrier
  smooth : ∀ x, x ∈ domain → ContMDiffAt (RI S) (RI S) ∞ val x

/-- The inverse of an actual base chart is an admissible parametrization. -/
def chartPlot (S : ComplexManifold.{u}) [IsManifold (RI S) ∞ S.carrier]
    (a : S.carrier) : Plot S where
  domain := (chartAt S.model a).target
  opens := (chartAt S.model a).open_target
  val := (chartAt S.model a).symm
  smooth x hx := (chartInverseOn S a).contMDiffAt
    ((chartAt S.model a).open_target.mem_nhds hx)

section Forms

variable {S G : ComplexManifold.{u}} [Group G.carrier]

def Allowed (T : TransitionAtlas S G) (i : S.carrier) (p : Plot S) (x : S.model) : Prop :=
  x ∈ p.domain ∧ p.val x ∈ T.dom i

private theorem allowedNear (T : TransitionAtlas S G) (i : S.carrier)
    (p : Plot S) (x : S.model) (h : Allowed T i p x) :
    ∀ᶠ y in 𝓝 x, Allowed T i p y := by
  have h₁ : ∀ᶠ y in 𝓝 x, y ∈ p.domain := p.opens.mem_nhds h.1
  have h₂ : ∀ᶠ s in 𝓝 (p.val x), s ∈ T.dom i := (T.opens i).mem_nhds h.2
  exact h₁.and ((p.smooth x h.1).continuousAt.eventually h₂)

def onPlot (T : TransitionAtlas S G) (i j : S.carrier) (p : Plot S) :
    S.model → G.carrier := fun x => T.g i j (p.val x)

private theorem transitionSmooth (T : TransitionAtlas S G) (i j : S.carrier)
    (p : Plot S) (x : S.model) (hi : Allowed T i p x) (hj : Allowed T j p x) :
    ContMDiffAt (RI S) (RI G) ∞ (onPlot T i j p) x :=
  (T.smooth i j _ hi.2 hj.2).comp x (p.smooth x hi.1)

private theorem transitionInverseSmooth (T : TransitionAtlas S G) (i j : S.carrier)
    (p : Plot S) (x : S.model) (hi : Allowed T i p x) (hj : Allowed T j p x) :
    ContMDiffAt (RI S) (RI G) ∞ (fun y => (onPlot T i j p y)⁻¹) x := by
  apply (transitionSmooth T j i p x hj hi).congr_of_eventuallyEq
  filter_upwards [allowedNear T i p x hi, allowedNear T j p x hj] with y hy hz
  have he : T.g i j (p.val y) * T.g j i (p.val y) = 1 :=
    (T.cocycle i j i _ hy.2 hz.2 hy.2).symm.trans (T.diagonal i _ hy.2)
  change (T.g i j (p.val y))⁻¹ = T.g j i (p.val y)
  calc
    _ = (T.g i j (p.val y))⁻¹ * 1 := (mul_one _).symm
    _ = _ := by
      rw [← he]
      simp [← mul_assoc]

abbrev Coefficients (S G : ComplexManifold.{u}) :=
  S.carrier → Plot S → S.model → (S.model →L[ℝ] G.model)

/-- Local smooth real one-forms. Values outside the indicated domains
are fixed at zero to make equality of representatives extensional. -/
structure FormLaw (T : TransitionAtlas S G) (A : Coefficients S G) : Prop where
  off : ∀ i p x, ¬ Allowed T i p x → A i p x = 0
  smooth : ∀ i p x, Allowed T i p x → ContDiffAt ℝ ∞ (A i p) x
  pull : ∀ (i : S.carrier) (p r : Plot S) (x : S.model) (f : S.model → S.model),
    Allowed T i r x → Allowed T i p (f x) → ContDiffAt ℝ ∞ f x →
    (∀ᶠ y in 𝓝 x, r.val y = p.val (f y)) →
    ∀ v, A i r x v = A i p (f x) (fderiv ℝ f x v)

/-- The coefficients on any parametrization are determined by the
ordinary local coefficient in the preferred base chart. -/
theorem FormLaw.chart_value [IsManifold (RI S) ∞ S.carrier]
    {T : TransitionAtlas S G} {A : Coefficients S G} (hA : FormLaw T A)
    (i : S.carrier) (p : Plot S) (x : S.model) (h : Allowed T i p x) (v : S.model) :
    A i p x v = A i (chartPlot S (p.val x)) (chartAt S.model (p.val x) (p.val x))
      (fderiv ℝ ((chartAt S.model (p.val x)) ∘ p.val) x v) := by
  let e := chartAt S.model (p.val x)
  have hc : p.val x ∈ e.source := mem_chart_source _ _
  have hn : ∀ᶠ s in 𝓝 (p.val x), s ∈ e.source := e.open_source.mem_nhds hc
  have hs : ContMDiffAt (RI S) (RI S) ∞ e (p.val x) :=
    (chartOn S (p.val x)).contMDiffAt (e.open_source.mem_nhds hc)
  have hf : ContDiffAt ℝ ∞ (e ∘ p.val) x :=
    contMDiffAt_iff_contDiffAt.mp (hs.comp x (p.smooth x h.1))
  have ha : Allowed T i (chartPlot S (p.val x)) (e (p.val x)) := by
    refine ⟨e.map_source hc, ?_⟩
    change e.symm (e (p.val x)) ∈ T.dom i
    rw [e.left_inv hc]
    exact h.2
  have he : ∀ᶠ y in 𝓝 x,
      p.val y = (chartPlot S (p.val x)).val ((e ∘ p.val) y) := by
    filter_upwards [(p.smooth x h.1).continuousAt.eventually hn] with y hy
    exact (e.left_inv hy).symm
  exact hA.pull i (chartPlot S (p.val x)) p x (e ∘ p.val) h ha hf he v

/-- Principal connections in local-section form. The decomposition in
`gaugeJetParts` is Aⱼ = Ad(gᵢⱼ⁻¹) Aᵢ + gᵢⱼ⁻¹ dgᵢⱼ. -/
abbrev Connection (T : TransitionAtlas S G) :=
  {A : Coefficients S G // FormLaw T A ∧
    ∀ i j p x, Allowed T i p x → Allowed T j p x → ∀ v,
      A j p x v = gaugeJet G (onPlot T i j p) x (v,A i p x v)}

/-- The homogeneous transformation rule for adjoint-valued one-forms.
A zero base direction kills the Maurer–Cartan term. -/
abbrev AdOneForm (T : TransitionAtlas S G) :=
  {a : Coefficients S G // FormLaw T a ∧
    ∀ i j p x, Allowed T i p x → Allowed T j p x → ∀ v,
      a j p x v = gaugeJet G (onPlot T i j p) x (0,a i p x v)}

def translate (T : TransitionAtlas S G) (A : Connection T) (a : AdOneForm T) :
    Connection T := by
  refine ⟨fun i p x => A.1 i p x + a.1 i p x, ⟨⟨?_,?_,?_⟩,?_⟩⟩
  · intro i p x hx
    rw [A.2.1.off i p x hx, a.2.1.off i p x hx, add_zero]
  · intro i p x hx
    exact (A.2.1.smooth i p x hx).add (a.2.1.smooth i p x hx)
  · intro i p r x f hr hp hf he v
    change A.1 i r x v + a.1 i r x v =
      A.1 i p (f x) (fderiv ℝ f x v) + a.1 i p (f x) (fderiv ℝ f x v)
    rw [A.2.1.pull i p r x f hr hp hf he v, a.2.1.pull i p r x f hr hp hf he v]
  · intro i j p x hi hj v
    change A.1 j p x v + a.1 j p x v =
      gaugeJet G (onPlot T i j p) x (v,A.1 i p x v + a.1 i p x v)
    rw [A.2.2 i j p x hi hj v, a.2.2 i j p x hi hj v, ← map_add]
    simp only [Prod.mk_add_mk, add_zero]

variable {H Y : ComplexManifold.{u}} [Group H.carrier]
  [MulAction G.carrier Y.carrier]
  [IsManifold (RI G) ∞ G.carrier] [IsManifold (RI H) ∞ H.carrier]

private def post (q : EffectiveQuotient G H Y) (A : Coefficients S G) :
    Coefficients S H := fun i p x => (dQ q).comp (A i p x)

private theorem postLaw (T : TransitionAtlas S G) (q : EffectiveQuotient G H Y)
    (A : Coefficients S G) (hA : FormLaw T A) :
    FormLaw (quotientAtlas T q) (post q A) := by
  constructor
  · intro i p x hx
    change (dQ q).comp (A i p x) = 0
    rw [hA.off i p x hx]
    apply ContinuousLinearMap.ext
    intro v
    exact map_zero (dQ q)
  · intro i p x hx
    have h : ContDiffAt ℝ ∞ (fun _ : S.model => dQ q) x := contDiffAt_const
    exact h.clm_comp (hA.smooth i p x hx)
  · intro i p r x f hr hp hf he v
    change dQ q (A i r x v) = dQ q (A i p (f x) (fderiv ℝ f x v))
    rw [hA.pull i p r x f hr hp hf he v]

/-- Project each local connection form by the quotient differential.
The transformation law proves independence of the chosen frame. -/
def project (T : TransitionAtlas S G) (q : EffectiveQuotient G H Y)
    (A : Connection T) : Connection (quotientAtlas T q) := by
  refine ⟨post q A.1, ⟨postLaw T q A.1 A.2.1,?_⟩⟩
  intro i j p x hi hj v
  change dQ q (A.1 j p x v) =
    gaugeJet H (fun y => q.hom (onPlot T i j p y)) x (v,dQ q (A.1 i p x v))
  rw [A.2.2 i j p x hi hj v]
  exact gaugeJetProject q (T.mulSmooth (p.val x))
    (transitionSmooth T i j p x hi hj) v (A.1 i p x v)

/-- The induced adjoint-bundle map q_* on smooth one-forms. -/
def pushAd (T : TransitionAtlas S G) (q : EffectiveQuotient G H Y)
    (a : AdOneForm T) : AdOneForm (quotientAtlas T q) := by
  refine ⟨post q a.1, ⟨postLaw T q a.1 a.2.1,?_⟩⟩
  intro i j p x hi hj v
  change dQ q (a.1 j p x v) =
    gaugeJet H (fun y => q.hom (onPlot T i j p y)) x (0,dQ q (a.1 i p x v))
  rw [a.2.2 i j p x hi hj v]
  exact gaugeJetProject q (T.mulSmooth (p.val x))
    (transitionSmooth T i j p x hi hj) 0 (a.1 i p x v)

theorem project_apply (T : TransitionAtlas S G) (q : EffectiveQuotient G H Y)
    (A : Connection T) (i : S.carrier) (p : Plot S) (x v : S.model) :
    (project T q A).1 i p x v = dQ q (A.1 i p x v) := rfl

theorem pushAd_apply (T : TransitionAtlas S G) (q : EffectiveQuotient G H Y)
    (a : AdOneForm T) (i : S.carrier) (p : Plot S) (x v : S.model) :
    (pushAd T q a).1 i p x v = dQ q (a.1 i p x v) := rfl

end Forms

/-! Smooth subordinate partitions on the base. We retain finite sums over
the pointwise supports so that the affine identities can be proved by
linearity of finite sums. -/

structure Weights (S : ComplexManifold.{u}) (U : S.carrier → Set S.carrier) where
  b : S.carrier → S.carrier → ℝ
  lf : LocallyFinite (fun i => Function.support (b i))
  subordinate : ∀ i, closure (Function.support (b i)) ⊆ U i
  smooth : ∀ i, ContMDiff (RI S) 𝓘(ℝ,ℝ) ∞ (b i)
  total : ∀ s, (∑ i ∈ (lf.point_finite s).toFinset, b i s) = 1

private theorem weightsExist {S G : ComplexManifold.{u}} [Group G.carrier]
    (T : TransitionAtlas S G) : Nonempty (Weights S T.dom) := by
  letI : FiniteDimensional ℝ S.model := FiniteDimensional.trans ℝ ℂ S.model
  letI : ProperSpace S.model := by infer_instance
  letI : LocallyCompactSpace S.carrier :=
    ChartedSpace.locallyCompactSpace S.model S.carrier
  letI : SigmaCompactSpace S.carrier := by infer_instance
  letI : IsManifold (RI S) ∞ S.carrier := Submersion.underlyingRealManifold
  have hex : ∃ ρ : SmoothPartitionOfUnity S.carrier (RI S) S.carrier Set.univ,
      ρ.IsSubordinate T.dom :=
    SmoothPartitionOfUnity.exists_isSubordinate _ isClosed_univ _ T.opens
      (fun s _ => Set.mem_iUnion.mpr ⟨s,T.center s⟩)
  obtain ⟨ρ,hρ⟩ := hex
  have hlf : LocallyFinite (fun i => Function.support (fun s => ρ i s)) :=
    ρ.locallyFinite
  refine ⟨⟨fun i s => ρ i s, hlf, ?_, ?_, ?_⟩⟩
  · exact hρ
  · intro i
    exact (ρ i).contMDiff
  · intro s
    let J := (hlf.point_finite s).toFinset
    have hsub : Function.support (fun i => ρ i s) ⊆ (J : Set S.carrier) := by
      intro i hi
      exact (hlf.point_finite s).mem_toFinset.mpr hi
    have hsum : finsum (fun i => ρ i s) = 1 := ρ.sum_eq_one (mem_univ s)
    have he : finsum (fun i => ρ i s) = ∑ i ∈ J, ρ i s :=
      finsum_eq_sum_of_support_subset _ hsub
    exact he.symm.trans hsum

namespace Weights

variable {S : ComplexManifold.{u}} {U : S.carrier → Set S.carrier}
  (w : Weights S U)

def active (s : S.carrier) : Finset S.carrier :=
  (w.lf.point_finite s).toFinset

theorem mem_active (s i : S.carrier) : i ∈ w.active s ↔ w.b i s ≠ 0 :=
  (w.lf.point_finite s).mem_toFinset

theorem inside (s i : S.carrier) (hi : i ∈ w.active s) : s ∈ U i := by
  apply w.subordinate i
  apply subset_closure
  exact (w.mem_active s i).mp hi

variable {F K : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup K] [NormedSpace ℝ K]

def mix (s : S.carrier) (f : S.carrier → F) : F :=
  ∑ i ∈ w.active s, w.b i s • f i

theorem mix_congr (s : S.carrier) {f g : S.carrier → F}
    (h : ∀ i ∈ w.active s, f i = g i) : w.mix s f = w.mix s g := by
  unfold mix
  apply Finset.sum_congr rfl
  intro i hi
  rw [h i hi]

theorem mix_const (s : S.carrier) (f : S.carrier → F) (a : F)
    (h : ∀ i ∈ w.active s, f i = a) : w.mix s f = a := by
  have he : w.mix s f = (∑ i ∈ w.active s, w.b i s) • a := by
    unfold mix
    rw [Finset.sum_smul]
    apply Finset.sum_congr rfl
    intro i hi
    rw [h i hi]
  have ht : (∑ i ∈ w.active s, w.b i s) = 1 := w.total s
  rw [he, ht, one_smul]

theorem map_mix (s : S.carrier) (L : F →ₗ[ℝ] K) (f : S.carrier → F) :
    L (w.mix s f) = w.mix s (fun i => L (f i)) := by
  simp only [mix, map_sum, map_smul]

theorem eval_mix (s : S.carrier) (f : S.carrier → (F →L[ℝ] K)) (v : F) :
    (w.mix s f) v = w.mix s (fun i => f i v) := by
  let ev : (F →L[ℝ] K) →ₗ[ℝ] K :=
    { toFun := fun L => L v
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  exact w.map_mix s ev f

theorem maps_to (s : S.carrier) (L : F →L[ℝ] K) (f : S.carrier → F) (a : K)
    (h : ∀ i ∈ w.active s, L (f i) = a) : L (w.mix s f) = a := by
  exact (w.map_mix s L.toLinearMap f).trans
    (w.mix_const s (fun i => L (f i)) a h)

/-- The base component of an affine combination of graphs remains v.
This preserves the inhomogeneous term of the connection law. -/
theorem affine_mix (s : S.carrier) (v : F) (L : (F × K) →L[ℝ] K)
    (f g : S.carrier → K) (h : ∀ i ∈ w.active s, g i = L (v,f i)) :
    w.mix s g = L (v,w.mix s f) := by
  let z : S.carrier → F × K := fun i => (v,f i)
  have hp : w.mix s z = (v,w.mix s f) := by
    apply Prod.ext
    · exact (w.map_mix s (ContinuousLinearMap.fst ℝ F K).toLinearMap z).trans
        (w.mix_const s (fun _ => v) v (fun _ _ => rfl))
    · exact w.map_mix s (ContinuousLinearMap.snd ℝ F K).toLinearMap z
  calc
    w.mix s g = w.mix s (fun i => L (z i)) := w.mix_congr s h
    _ = L (w.mix s z) := (w.map_mix s L.toLinearMap z).symm
    _ = L (v,w.mix s f) := by rw [hp]

private theorem smoothFiniteSum (J : Finset S.carrier)
    (f : S.carrier → S.model → F) (x : S.model)
    (h : ∀ i, ContDiffAt ℝ ∞ (f i) x) :
    ContDiffAt ℝ ∞ (fun y => ∑ i ∈ J, f i y) x := by
  induction J using Finset.induction_on with
  | empty =>
      simp only [Finset.sum_empty]
      exact contDiffAt_const
  | insert i J hi ih =>
      simp only [Finset.sum_insert hi]
      exact (h i).add ih

/-- Local finiteness gives a single finite sum on a neighborhood.
At a point outside the assigned open set, the corresponding summand
vanishes on a neighborhood by the closed support condition. -/
theorem mix_smooth (p : Plot S) (x : S.model) (hx : x ∈ p.domain)
    (f : S.carrier → S.model → F)
    (hf : ∀ i, p.val x ∈ U i → ContDiffAt ℝ ∞ (f i) x) :
    ContDiffAt ℝ ∞ (fun y => w.mix (p.val y) (fun i => f i y)) x := by
  let t : S.carrier → S.model → F := fun i y => w.b i (p.val y) • f i y
  have ht (i : S.carrier) : ContDiffAt ℝ ∞ (t i) x := by
    by_cases hi : p.val x ∈ U i
    · have hb : ContDiffAt ℝ ∞ (fun y => w.b i (p.val y)) x :=
        contMDiffAt_iff_contDiffAt.mp ((w.smooth i (p.val x)).comp x (p.smooth x hx))
      exact hb.smul (hf i hi)
    · have hn : p.val x ∈ (closure (Function.support (w.b i)))ᶜ :=
        fun h => hi (w.subordinate i h)
      have ho : ∀ᶠ s in 𝓝 (p.val x), s ∈ (closure (Function.support (w.b i)))ᶜ :=
        isClosed_closure.isOpen_compl.mem_nhds hn
      have hz : ContDiffAt ℝ ∞ (fun _ : S.model => (0 : F)) x := contDiffAt_const
      apply hz.congr_of_eventuallyEq
      filter_upwards [(p.smooth x hx).continuousAt.eventually ho] with y hy
      have he : w.b i (p.val y) = 0 := by
        by_contra hne
        exact hy (subset_closure (show p.val y ∈ Function.support (w.b i) from hne))
      simp only [t, he, zero_smul]
  obtain ⟨N,hN,hJ⟩ := w.lf (p.val x)
  have hn : ∀ᶠ s in 𝓝 (p.val x), s ∈ N := hN
  apply (smoothFiniteSum (S := S) hJ.toFinset t x ht).congr_of_eventuallyEq
  filter_upwards [(p.smooth x hx).continuousAt.eventually hn] with y hy
  have hsub : w.active (p.val y) ⊆ hJ.toFinset := by
    intro i hi
    apply hJ.mem_toFinset.mpr
    have hm : p.val y ∈ Function.support (w.b i) := (w.mem_active _ _).mp hi
    exact ⟨p.val y, ⟨hm,hy⟩⟩
  change (∑ i ∈ w.active (p.val y), t i y) = ∑ i ∈ hJ.toFinset, t i y
  apply Finset.sum_subset hsub
  intro i _ hi
  have he : w.b i (p.val y) = 0 := by
    by_contra hne
    exact hi ((w.mem_active _ _).mpr hne)
  simp only [t, he, zero_smul]

end Weights

section Lift

variable {S G H Y : ComplexManifold.{u}} [Group G.carrier] [Group H.carrier]
  [MulAction G.carrier Y.carrier]
  [IsManifold (RI G) ∞ G.carrier] [IsManifold (RI H) ∞ H.carrier]
  (T : TransitionAtlas S G) (q : EffectiveQuotient G H Y)
  (B : Connection (quotientAtlas T q)) (r : H.model →L[ℝ] G.model)

/-- Lift the coefficient of the effective connection in frame i. On the
restriction to its domain, express this lift in every frame j using the
principal connection transformation law. -/
private def trial (i j : S.carrier) (p : Plot S) (x : S.model) :
    S.model →L[ℝ] G.model :=
  (gaugeJet G (onPlot T i j p) x).comp
    ((ContinuousLinearMap.id ℝ S.model).prod (r.comp (B.1 i p x)))

private theorem trial_value (i j : S.carrier) (p : Plot S) (x v : S.model) :
    trial T q B r i j p x v =
      gaugeJet G (onPlot T i j p) x (v,r (B.1 i p x v)) := rfl

private theorem trial_smooth (i j : S.carrier) (p : Plot S) (x : S.model)
    (hi : Allowed T i p x) (hj : Allowed T j p x) :
    ContDiffAt ℝ ∞ (trial T q B r i j p) x := by
  have hg : ∀ᶠ y in 𝓝 x,
      ContMDiffAt (RI S) (RI G) ∞ (onPlot T i j p) y ∧
      ContMDiffAt (RI S) (RI G) ∞ (fun t => (onPlot T i j p t)⁻¹) y := by
    filter_upwards [allowedNear T i p x hi, allowedNear T j p x hj] with y hy hz
    exact ⟨transitionSmooth T i j p y hy hz, transitionInverseSmooth T i j p y hy hz⟩
  have hJ := gaugeJetSmooth (T.mulSmooth (p.val x)) hg
  have hr : ContDiffAt ℝ ∞ (fun _ : S.model => r) x := contDiffAt_const
  have hB := B.2.1.smooth i p x hi
  exact hJ.clm_comp (graphSmooth (hr.clm_comp hB))

private theorem trial_pull (i j : S.carrier) (p p' : Plot S) (x : S.model)
    (f : S.model → S.model)
    (hi' : Allowed T i p' x) (_hj' : Allowed T j p' x)
    (hi : Allowed T i p (f x)) (hj : Allowed T j p (f x))
    (hf : ContDiffAt ℝ ∞ f x) (he : ∀ᶠ y in 𝓝 x, p'.val y = p.val (f y))
    (v : S.model) :
    trial T q B r i j p' x v = trial T q B r i j p (f x) (fderiv ℝ f x v) := by
  have ht : ∀ᶠ y in 𝓝 x, onPlot T i j p' y = onPlot T i j p (f y) := by
    filter_upwards [he] with y hy
    exact congrArg (T.g i j) hy
  simp only [trial_value]
  rw [B.2.1.pull i p p' x f hi' hi hf he v]
  exact gaugeJetPull (T.mulSmooth (p'.val x))
    (transitionSmooth T i j p (f x) hi hj) hf ht v _

private theorem trial_change (i j k : S.carrier) (p : Plot S) (x : S.model)
    (hi : Allowed T i p x) (hj : Allowed T j p x) (hk : Allowed T k p x)
    (v : S.model) :
    trial T q B r i k p x v =
      gaugeJet G (onPlot T j k p) x (v,trial T q B r i j p x v) := by
  have he : ∀ᶠ y in 𝓝 x,
      onPlot T i k p y = onPlot T i j p y * onPlot T j k p y := by
    filter_upwards [allowedNear T i p x hi, allowedNear T j p x hj,
      allowedNear T k p x hk] with y hy hz hw
    exact T.cocycle i j k _ hy.2 hz.2 hw.2
  simp only [trial_value]
  exact gaugeJetChain (T.mulSmooth (p.val x)) (transitionSmooth T i j p x hi hj)
    (transitionSmooth T j k p x hj hk) he v (r (B.1 i p x v))

/-- Every local lift projects to the prescribed effective connection in
every frame on its domain. -/
private theorem trial_projects (hr : ∀ b, dQ q (r b) = b)
    (i j : S.carrier) (p : Plot S) (x : S.model)
    (hi : Allowed T i p x) (hj : Allowed T j p x) (v : S.model) :
    dQ q (trial T q B r i j p x v) = B.1 j p x v := by
  rw [trial_value, gaugeJetProject q (T.mulSmooth (p.val x))
    (transitionSmooth T i j p x hi hj), hr]
  exact (B.2.2 i j p x hi hj v).symm

variable (w : Weights S T.dom)

private def glued (j : S.carrier) (p : Plot S) (x : S.model) :
    S.model →L[ℝ] G.model :=
  if Allowed T j p x then
    w.mix (p.val x) (fun i => trial T q B r i j p x) else 0

private theorem glued_value (j : S.carrier) (p : Plot S) (x : S.model)
    (hj : Allowed T j p x) (v : S.model) :
    glued T q B r w j p x v =
      w.mix (p.val x) (fun i => trial T q B r i j p x v) := by
  unfold glued
  rw [ite_eq_left hj]
  exact w.eval_mix (p.val x) (fun i => trial T q B r i j p x) v

/-- The weights are pulled back from the base and hence are invariant
under the principal action. The affine combination preserves the full
connection law, including its vertical generator term. -/
private def gluedConnection : Connection T := by
  refine ⟨glued T q B r w, ⟨⟨?_,?_,?_⟩,?_⟩⟩
  · intro j p x hx
    unfold glued
    exact ite_eq_right hx
  · intro j p x hj
    have hs := w.mix_smooth p x hj.1
      (fun i y => trial T q B r i j p y)
      (fun i hi => trial_smooth T q B r i j p x ⟨hj.1,hi⟩ hj)
    apply hs.congr_of_eventuallyEq
    filter_upwards [allowedNear T j p x hj] with y hy
    unfold glued
    exact ite_eq_left hy
  · intro j p p' x f hj' hj hf he v
    rw [glued_value T q B r w j p' x hj' v,
      glued_value T q B r w j p (f x) hj (fderiv ℝ f x v), he.self_of_nhds]
    apply w.mix_congr
    intro i hi
    have hm : p.val (f x) ∈ T.dom i := w.inside _ i hi
    have hm' : p'.val x ∈ T.dom i := by
      rw [he.self_of_nhds]
      exact hm
    exact trial_pull T q B r i j p p' x f ⟨hj'.1,hm'⟩ hj'
      ⟨hj.1,hm⟩ hj hf he v
  · intro j k p x hj hk v
    rw [glued_value T q B r w k p x hk v, glued_value T q B r w j p x hj v]
    apply w.affine_mix
    intro i hi
    exact trial_change T q B r i j k p x ⟨hj.1,w.inside _ i hi⟩ hj hk v

end Lift

section Surjectivity

variable {S G H Y : ComplexManifold.{u}} [Group G.carrier] [Group H.carrier]
  [MulAction G.carrier Y.carrier]

private theorem projectSurjective (T : TransitionAtlas S G)
    (q : EffectiveQuotient G H Y) : Function.Surjective (project T q) := by
  intro B
  obtain ⟨r,hr⟩ := differentialSplit q
  obtain ⟨w⟩ := weightsExist T
  refine ⟨gluedConnection T q B r w,?_⟩
  apply Subtype.ext
  funext j p x
  apply ContinuousLinearMap.ext
  intro v
  change dQ q (glued T q B r w j p x v) = B.1 j p x v
  by_cases hj : Allowed T j p x
  · rw [glued_value T q B r w j p x hj v]
    apply w.maps_to
    intro i hi
    exact trial_projects T q B r hr i j p x
      ⟨hj.1,w.inside _ i hi⟩ hj v
  · have hz : B.1 j p x = 0 := B.2.1.off j p x hj
    unfold glued
    rw [ite_eq_right hj,hz]
    exact map_zero (dQ q)

/-- Li–Sheng, Associated bundles, the effective reduction in Lemma 2.31.
Projection of principal connection forms onto the effective principal
quotient is surjective. Its translation map is the induced adjoint-bundle
quotient on all smooth real one-forms. The complex Lie group and
holomorphic action hypotheses retain the associated-bundle context. -/
theorem projection_surjective_affine
    {E P : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace P] [ChartedSpace E P]
    (D : SmoothPrincipal S G E P) (_hg : ComplexGroup G) (_hy : HolAction G Y)
    (q : EffectiveQuotient G H Y) :
    Function.Surjective (project (atlasOf D) q) ∧
      ∀ (A : Connection (atlasOf D)) (α : AdOneForm (atlasOf D)),
        project (atlasOf D) q (translate (atlasOf D) A α) =
          translate (quotientAtlas (atlasOf D) q)
            (project (atlasOf D) q A) (pushAd (atlasOf D) q α) := by
  refine ⟨projectSurjective (atlasOf D) q,?_⟩
  intro A α
  apply Subtype.ext
  funext i p x
  apply ContinuousLinearMap.ext
  intro v
  exact map_add (dQ q) (A.1 i p x v) (α.1 i p x v)

end Surjectivity

end NzLean.DifferentialGeometry.LiftEffectivePrincipalConnections

end
