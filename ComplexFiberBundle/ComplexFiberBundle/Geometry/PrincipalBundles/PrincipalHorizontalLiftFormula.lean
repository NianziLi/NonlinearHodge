import ComplexFiberBundle.Geometry.Energy.TangentSymplecticConnection
import ComplexFiberBundle.Geometry.ChernConnections.EqualityOfInducedConnections

/-!
Li–Sheng, arXiv 2602.13838v3, Associated bundles, line 1009,
proof of lem:b_rel_holo_associated used in Lemma 2.31.

We use the real principal atlas and tangent plots of Lemma426.
The tangent models B, L and T represent tangent vectors of the base,
the group and the total space, respectively. The Lie algebra is the
fiber of the group tangent bundle at 1. Smoothness of the form and
of the lift is expressed using the same tangent plot convention.
We construct the horizontal lift from the two connection form laws.
-/

noncomputable section

open Filter Set
open scoped Manifold ContDiff Topology
open NzLean.RelativelyKahlerFibrations.Lemma426

set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6
set_option maxHeartbeats 2700000

namespace NzLean.DifferentialGeometry.PrincipalHorizontalLiftFormula

section Calculus

variable {D E F X Y Z : Type}
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace X] [ChartedSpace D X]
  [TopologicalSpace Y] [ChartedSpace E Y]
  [TopologicalSpace Z] [ChartedSpace F Z]

private theorem toMD {f : X → Y} {x : X}
    (hf : ContMDiffAt 𝓘(ℝ,D) 𝓘(ℝ,E) ∞ f x) :
    MDifferentiableAt 𝓘(ℝ,D) 𝓘(ℝ,E) f x :=
  hf.mdifferentiableAt (by simp)

private theorem chainD {f : X → Y} {g : Y → Z} {x : X}
    (hf : MDifferentiableAt 𝓘(ℝ,D) 𝓘(ℝ,E) f x)
    (hg : MDifferentiableAt 𝓘(ℝ,E) 𝓘(ℝ,F) g (f x)) (v : D) :
    tangentD ℝ D F (g ∘ f) x v =
      tangentD ℝ E F g (f x) (tangentD ℝ D E f x v) := by
  have he := (hg.hasMFDerivAt.comp x hf.hasMFDerivAt).mfderiv
  exact congrArg (fun l : D →L[ℝ] F => l v) he

private theorem idD (x : X) (v : D) :
    tangentD ℝ D D (id : X → X) x v = v := by
  unfold tangentD
  rw [mfderiv_id] <;> rfl

private theorem constD (x : X) (y : Y) (v : D) :
    tangentD ℝ D E (fun _ : X => y) x v = 0 := by
  unfold tangentD
  rw [mfderiv_const] <;> rfl

private theorem germIdD {f : X → X} {x : X}
    (hf : f =ᶠ[𝓝 x] id) (v : D) :
    tangentD ℝ D D f x v = v := by
  have he : tangentD ℝ D D f x = tangentD ℝ D D (id : X → X) x := by
    unfold tangentD
    apply Filter.EventuallyEq.mfderiv_eq
    exact hf
  rw [he, idD]

end Calculus

variable {B L T S H P : Type}
  [NormedAddCommGroup B] [NormedSpace ℝ B]
  [NormedAddCommGroup L] [NormedSpace ℝ L]
  [NormedAddCommGroup T] [NormedSpace ℝ T]
  [TopologicalSpace S] [ChartedSpace B S] [IsManifold 𝓘(ℝ,B) ∞ S]
  [Group H] [TopologicalSpace H] [ChartedSpace L H]
  [IsManifold 𝓘(ℝ,L) ∞ H]
  [TopologicalSpace P] [ChartedSpace T P] [IsManifold 𝓘(ℝ,T) ∞ P]

/-- Smoothness of the fiberwise linear map TP → T₁G, tested on smooth
families of tangent vectors. The target is viewed inside TG over 1. -/
def SmoothLieForm (G : Type) [Group G] [TopologicalSpace G] [ChartedSpace L G]
    (A : P → T →L[ℝ] L) : Prop :=
  ∀ (W Z : Type) [NormedAddCommGroup W] [NormedSpace ℝ W]
    [TopologicalSpace Z] [ChartedSpace W Z] [IsManifold 𝓘(ℝ,W) ∞ Z]
    (a : Z) (r : Z → P) (u : Z → T),
    TangentPlot T W a r u →
    TangentPlot L W a (fun _ : Z => (1 : G)) (fun z => A (r z) (u z))

variable (π : PrincipalAtlas ℝ B L T S H P)

/-- The fundamental vertical vector map Dℓ_p at the group identity. -/
def fundamental (p : P) : L →L[ℝ] T :=
  tangentD ℝ L T (fun k : H => π.act (p,k)) (1 : H)

/-- The differential of the right translation by g. -/
def rightD (p : P) (g : H) : T →L[ℝ] T :=
  tangentD ℝ T T (fun q : P => π.act (q,g)) p

/-- The two equations characterizing a horizontal lift. -/
def IsHorizontalLift (A : P → T →L[ℝ] L) (h : P → B →L[ℝ] T) : Prop :=
  ∀ (p : P) (v : B),
    tangentD ℝ T B π.proj p (h p v) = v ∧ A p (h p v) = 0

/-- Local sections are represented by maps defined on S whose section
and smoothness conditions hold on the specified open set. The expression
A (σ s) (Dσ v) is the value of the pulled back form a at v. -/
def SectionIdentity (A : P → T →L[ℝ] L) (h : P → B →L[ℝ] T) : Prop :=
  ∀ (U : Set S) (σ : S → P), IsOpen U →
    (∀ s ∈ U, π.proj (σ s) = s ∧
      ContMDiffAt 𝓘(ℝ,B) 𝓘(ℝ,T) ∞ σ s) →
    ∀ s ∈ U, ∀ (g : H) (v : B),
      h (π.act (σ s,g)) v = rightD π (σ s) g
        (tangentD ℝ B T σ s v -
          fundamental π (σ s) (A (σ s) (tangentD ℝ B T σ s v)))

private theorem rightSmooth (p : P) (g : H) :
    ContMDiffAt 𝓘(ℝ,T) 𝓘(ℝ,T) ∞ (fun q : P => π.act (q,g)) p := by
  have hi : ContMDiffAt 𝓘(ℝ,T) 𝓘(ℝ,T) ∞ (id : P → P) p := by
    apply contMDiffAt_id
  have hc : ContMDiffAt 𝓘(ℝ,T) 𝓘(ℝ,L) ∞ (fun _ : P => g) p := by
    apply contMDiffAt_const
  exact (π.regularAct (p,g)).comp p (hi.prodMk hc)

private theorem rightProjects (p : P) (g : H) (u : T) :
    tangentD ℝ T B π.proj (π.act (p,g)) (rightD π p g u) =
      tangentD ℝ T B π.proj p u := by
  have he := chainD (toMD (rightSmooth π p g))
    (toMD (π.regularProj (π.act (p,g)))) u
  have ho : π.proj ∘ (fun q : P => π.act (q,g)) = π.proj := by
    funext q
    exact π.over q g
  rw [ho] at he
  exact he.symm

private theorem vertical (p : P) (ξ : L) :
    tangentD ℝ T B π.proj p (fundamental π p ξ) = 0 := by
  let o : H → P := fun k => π.act (p,k)
  have hc : ContMDiffAt 𝓘(ℝ,L) 𝓘(ℝ,T) ∞ (fun _ : H => p) 1 := by
    apply contMDiffAt_const
  have hi : ContMDiffAt 𝓘(ℝ,L) 𝓘(ℝ,L) ∞ (id : H → H) 1 := by
    apply contMDiffAt_id
  have hs : ContMDiffAt 𝓘(ℝ,L) 𝓘(ℝ,T) ∞ o 1 :=
    (π.regularAct (p,1)).comp 1 (hc.prodMk hi)
  have ho : π.proj ∘ o = fun _ : H => π.proj p := funext (π.over p)
  have h1 : o 1 = p := π.rightOne p
  have he := chainD (toMD hs) (toMD (π.regularProj (o 1))) ξ
  rw [ho, constD, h1] at he
  exact he.symm

private theorem sectionProjects {σ : S → P} {s : S}
    (hs : ContMDiffAt 𝓘(ℝ,B) 𝓘(ℝ,T) ∞ σ s)
    (ho : π.proj ∘ σ =ᶠ[𝓝 s] id) (v : B) :
    tangentD ℝ T B π.proj (σ s) (tangentD ℝ B T σ s v) = v := by
  have he := chainD (toMD hs) (toMD (π.regularProj (σ s))) v
  rw [germIdD ho v] at he
  exact he.symm

section ActionDifferential

variable {D X : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [TopologicalSpace X] [ChartedSpace D X]

private theorem pairD {r : X → P} {k : X → H} {x : X}
    (hr : MDifferentiableAt 𝓘(ℝ,D) 𝓘(ℝ,T) r x)
    (hk : MDifferentiableAt 𝓘(ℝ,D) 𝓘(ℝ,L) k x) (v : D) :
    tangentD ℝ D T (fun y => π.act (r y,k y)) x v =
      productD ℝ T L T π.act (r x) (k x)
        (tangentD ℝ D T r x v,tangentD ℝ D L k x v) := by
  have ha := (π.regularAct (r x,k x)).mdifferentiableAt (by simp)
  have he := (ha.hasMFDerivAt.comp x
    (hr.hasMFDerivAt.prodMk hk.hasMFDerivAt)).mfderiv
  exact congrArg (fun l : D →L[ℝ] T => l v) he

private theorem baseAxis (p : P) (u : T) :
    productD ℝ T L T π.act p 1 (u,0) = u := by
  have hi : MDifferentiableAt 𝓘(ℝ,T) 𝓘(ℝ,T) (id : P → P) p := by
    apply mdifferentiableAt_id
  have hc : MDifferentiableAt 𝓘(ℝ,T) 𝓘(ℝ,L) (fun _ : P => (1 : H)) p := by
    apply mdifferentiableAt_const
  have he : tangentD ℝ T T (fun q : P => π.act (q,1)) p u =
      productD ℝ T L T π.act p 1
        (tangentD ℝ T T (id : P → P) p u,
          tangentD ℝ T L (fun _ : P => (1 : H)) p u) :=
    pairD π hi hc u
  have h1 : (fun q : P => π.act (q,1)) = id := funext π.rightOne
  simp only [h1, idD, constD] at he
  exact he.symm

private theorem groupAxis (p : P) (ξ : L) :
    productD ℝ T L T π.act p 1 (0,ξ) = fundamental π p ξ := by
  have hc : MDifferentiableAt 𝓘(ℝ,L) 𝓘(ℝ,T) (fun _ : H => p) 1 := by
    apply mdifferentiableAt_const
  have hi : MDifferentiableAt 𝓘(ℝ,L) 𝓘(ℝ,L) (id : H → H) 1 := by
    apply mdifferentiableAt_id
  have he := pairD π hc hi ξ
  simp only [constD, idD] at he
  exact he.symm

/-- Differentiating a varying right action at group coordinate 1 adds
its fundamental vertical velocity to the total space velocity. -/
private theorem actionAtOne {r : X → P} {k : X → H} {x : X}
    (hr : MDifferentiableAt 𝓘(ℝ,D) 𝓘(ℝ,T) r x)
    (hk : MDifferentiableAt 𝓘(ℝ,D) 𝓘(ℝ,L) k x)
    (h1 : k x = 1) (v : D) :
    tangentD ℝ D T (fun y => π.act (r y,k y)) x v =
      tangentD ℝ D T r x v + fundamental π (r x) (tangentD ℝ D L k x v) := by
  have haxes (a : T) (b : L) :
      (a,b) = (a,(0 : L)) + ((0 : T),b) := by
    apply Prod.ext
    · exact (add_zero a).symm
    · exact (zero_add b).symm
  rw [pairD π hr hk v, h1,
    haxes (tangentD ℝ D T r x v) (tangentD ℝ D L k x v),
    map_add, baseAxis π, groupAxis π]

end ActionDifferential

/-- Recenter a principal trivialization so that its section passes
through the specified point and its group coordinate there is 1. -/
private theorem centered
    (hmul : ContMDiff ((𝓘(ℝ,L)).prod (𝓘(ℝ,L))) 𝓘(ℝ,L) ∞
      (fun z : H × H => z.1 * z.2)) (p : P) :
    ∃ (σ : S → P) (τ : P → H),
      σ (π.proj p) = p ∧ τ p = 1 ∧
      ContMDiffAt 𝓘(ℝ,B) 𝓘(ℝ,T) ∞ σ (π.proj p) ∧
      ContMDiffAt 𝓘(ℝ,T) 𝓘(ℝ,L) ∞ τ p ∧
      (π.proj ∘ σ =ᶠ[𝓝 (π.proj p)] id) ∧
      ((fun q : P => π.act (σ (π.proj q),τ q)) =ᶠ[𝓝 p] id) := by
  obtain ⟨U,r,t,hU,hp,hr,ht⟩ := π.frames (π.proj p)
  let σ : S → P := fun s => π.act (r s,t p)
  let τ : P → H := fun q => (t p)⁻¹ * t q
  refine ⟨σ,τ,(ht p hp).1,inv_mul_cancel (t p),?_,?_,?_,?_⟩
  · exact (rightSmooth π (r (π.proj p)) (t p)).comp (π.proj p)
      (hr (π.proj p) hp).2.1
  · have hc : ContMDiffAt 𝓘(ℝ,T) 𝓘(ℝ,L) ∞
        (fun _ : P => (t p)⁻¹) p := by
      apply contMDiffAt_const
    let pairMap : P → H × H := fun q => ((t p)⁻¹,t q)
    have hpair : ContMDiffAt 𝓘(ℝ,T) ((𝓘(ℝ,L)).prod (𝓘(ℝ,L))) ∞ pairMap p :=
      hc.prodMk (ht p hp).2
    change ContMDiffAt 𝓘(ℝ,T) 𝓘(ℝ,L) ∞
      ((fun z : H × H => z.1 * z.2) ∘ pairMap) p
    exact (hmul (pairMap p)).comp p hpair
  · filter_upwards [hU.mem_nhds hp] with s hs
    exact (π.over (r s) (t p)).trans (hr s hs).1
  · filter_upwards [(π.regularProj p).continuousAt (hU.mem_nhds hp)] with q hq
    change π.act (π.act (r (π.proj q),t p),(t p)⁻¹ * t q) = q
    rw [π.rightMul, ← mul_assoc, mul_inv_cancel, one_mul]
    exact (ht q hq).1

/-- A vertical tangent vector is fundamental, by differentiating a
centered trivialization. Reproduction then separates horizontal lifts. -/
private theorem uniqueValue
    (hmul : ContMDiff ((𝓘(ℝ,L)).prod (𝓘(ℝ,L))) 𝓘(ℝ,L) ∞
      (fun z : H × H => z.1 * z.2))
    (A : P → T →L[ℝ] L)
    (rep : ∀ (p : P) (ξ : L), A p (fundamental π p ξ) = ξ)
    {p : P} {v : B} {u w : T}
    (hu : tangentD ℝ T B π.proj p u = v ∧ A p u = 0)
    (hw : tangentD ℝ T B π.proj p w = v ∧ A p w = 0) :
    u = w := by
  let y : T := u - w
  have hp0 : tangentD ℝ T B π.proj p y = 0 := by
    dsimp only [y]
    rw [map_sub, hu.1, hw.1, sub_self]
  have ha0 : A p y = 0 := by
    dsimp only [y]
    rw [map_sub, hu.2, hw.2, sub_self]
  obtain ⟨σ,τ,hp,h1,hs,ht,_,hnear⟩ := centered π hmul p
  let f : P → P := σ ∘ π.proj
  have hf : MDifferentiableAt 𝓘(ℝ,T) 𝓘(ℝ,T) f p :=
    (toMD hs).comp p (toMD (π.regularProj p))
  have hf0 : tangentD ℝ T T f p y = 0 := by
    have he := chainD (toMD (π.regularProj p)) (toMD hs) y
    rw [hp0, map_zero] at he
    exact he
  have hfp : f p = p := hp
  have hi : (fun q : P => π.act (f q,τ q)) =ᶠ[𝓝 p] id := hnear
  have he := actionAtOne π hf (toMD ht) h1 y
  rw [germIdD hi y, hf0, zero_add, hfp] at he
  have hz := rep p (tangentD ℝ T L τ p y)
  rw [← he, ha0] at hz
  rw [← hz, map_zero] at he
  exact sub_eq_zero.mp he

/-- Subtracting the fundamental vector of the form preserves the
projection and makes the resulting vector horizontal. -/
private theorem corrected
    (A : P → T →L[ℝ] L)
    (rep : ∀ (p : P) (ξ : L), A p (fundamental π p ξ) = ξ)
    {p : P} {v : B} {u : T}
    (hu : tangentD ℝ T B π.proj p u = v) :
    tangentD ℝ T B π.proj p (u - fundamental π p (A p u)) = v ∧
      A p (u - fundamental π p (A p u)) = 0 := by
  constructor
  · rw [map_sub, vertical π, hu, sub_zero]
  · rw [map_sub, rep, sub_self]

private theorem existsUniqueLift
    (hmul : ContMDiff ((𝓘(ℝ,L)).prod (𝓘(ℝ,L))) 𝓘(ℝ,L) ∞
      (fun z : H × H => z.1 * z.2))
    (A : P → T →L[ℝ] L)
    (rep : ∀ (p : P) (ξ : L), A p (fundamental π p ξ) = ξ) :
    ∃! h : P → B →L[ℝ] T, IsHorizontalLift π A h := by
  have each (p : P) : ∃ l : B →L[ℝ] T, ∀ v : B,
      tangentD ℝ T B π.proj p (l v) = v ∧ A p (l v) = 0 := by
    obtain ⟨σ,_,hp,_,hs,_,ho,_⟩ := centered π hmul p
    let D := tangentD ℝ B T σ (π.proj p)
    refine ⟨D - (fundamental π p).comp ((A p).comp D),?_⟩
    intro v
    have he := sectionProjects π hs ho v
    rw [hp] at he
    exact corrected π A rep he
  let h : P → B →L[ℝ] T := fun p => Classical.choose (each p)
  have hh : IsHorizontalLift π A h := fun p => Classical.choose_spec (each p)
  refine ⟨h,hh,?_⟩
  intro k hk
  funext p
  apply ContinuousLinearMap.ext
  intro v
  exact uniqueValue π hmul A rep (hk p v) (hh p v)

/-- If q has velocity u and k starts at 1 with velocity ξ, the curve
q(t) k(t)⁻¹ g has velocity DR_g applied to u minus the fundamental
vector of ξ. Differentiating (q(t) k(t)⁻¹) k(t) = q(t) gives the
subtraction directly. -/
private theorem correctedCurve
    (hinv : ContMDiff 𝓘(ℝ,L) 𝓘(ℝ,L) ∞ (fun k : H => k⁻¹))
    (g : H) {q : ℝ → P} {k : ℝ → H} {p : P} {u : T} {ξ : L}
    (hq : q 0 = p ∧ MDifferentiableAt 𝓘(ℝ,ℝ) 𝓘(ℝ,T) q 0 ∧
      tangentD ℝ ℝ T q 0 1 = u)
    (hk : k 0 = 1 ∧ MDifferentiableAt 𝓘(ℝ,ℝ) 𝓘(ℝ,L) k 0 ∧
      tangentD ℝ ℝ L k 0 1 = ξ) :
    let c : ℝ → P := fun t => π.act (π.act (q t,(k t)⁻¹),g)
    c 0 = π.act (p,g) ∧ MDifferentiableAt 𝓘(ℝ,ℝ) 𝓘(ℝ,T) c 0 ∧
      tangentD ℝ ℝ T c 0 1 = rightD π p g (u - fundamental π p ξ) := by
  let d : ℝ → P := fun t => π.act (q t,(k t)⁻¹)
  have hd0 : d 0 = p := by
    change π.act (q 0,(k 0)⁻¹) = p
    rw [hk.1, inv_one, π.rightOne, hq.1]
  have hki : MDifferentiableAt 𝓘(ℝ,ℝ) 𝓘(ℝ,L) (fun t : ℝ => (k t)⁻¹) 0 :=
    (toMD (hinv (k 0))).comp 0 hk.2.1
  have hd : MDifferentiableAt 𝓘(ℝ,ℝ) 𝓘(ℝ,T) d 0 := by
    have hp := (hq.2.1.hasMFDerivAt.prodMk hki.hasMFDerivAt).mdifferentiableAt
    exact ((π.regularAct (q 0,(k 0)⁻¹)).mdifferentiableAt (by simp)).comp 0 hp
  have recover : (fun t : ℝ => π.act (d t,k t)) = q := by
    funext t
    change π.act (π.act (q t,(k t)⁻¹),k t) = q t
    rw [π.rightMul, inv_mul_cancel, π.rightOne]
  have he := actionAtOne π hd hk.2.1 hk.1 (1 : ℝ)
  rw [recover, hq.2.2, hd0, hk.2.2] at he
  have hv : tangentD ℝ ℝ T d 0 1 = u - fundamental π p ξ :=
    eq_sub_iff_add_eq.mpr he.symm
  have hr := toMD (rightSmooth π (d 0) g)
  have hg := chainD hd hr (1 : ℝ)
  rw [hd0, hv] at hg
  exact ⟨congrArg (fun x : P => π.act (x,g)) hd0,hr.comp 0 hd,hg⟩

section Plots

variable {W Z : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
  [TopologicalSpace Z] [ChartedSpace W Z] [IsManifold 𝓘(ℝ,W) ∞ Z]
  {a : Z}

/-- Differentiating a smooth local section takes tangent plots to
tangent plots, by composition of their representing curves. -/
private theorem sectionPlot {s : Z → S} {b : Z → B} {σ : S → P}
    (hb : TangentPlot B W a s b)
    (hσ : ∀ᶠ z in 𝓝 a, ContMDiffAt 𝓘(ℝ,B) 𝓘(ℝ,T) ∞ σ (s z)) :
    TangentPlot T W a (σ ∘ s)
      (fun z => tangentD ℝ B T σ (s z) (b z)) := by
  obtain ⟨c,hc,hv⟩ := hb
  have ha : ContMDiffAt 𝓘(ℝ,B) 𝓘(ℝ,T) ∞ σ (c (a,0)) := by
    rw [hv.self_of_nhds.1]
    exact hσ.self_of_nhds
  refine ⟨σ ∘ c,ha.comp (a,0) hc,?_⟩
  filter_upwards [hv,hσ] with z hz hsm
  have hd : MDifferentiableAt 𝓘(ℝ,B) 𝓘(ℝ,T) σ (c (z,0)) := by
    rw [hz.1]
    exact toMD hsm
  have he : tangentD ℝ ℝ T (fun t : ℝ => σ (c (z,t))) 0 1 =
      tangentD ℝ B T σ (c (z,0))
        (tangentD ℝ ℝ B (fun t : ℝ => c (z,t)) 0 1) :=
    chainD hz.2.1 hd (1 : ℝ)
  rw [hz.1, hz.2.2] at he
  exact ⟨congrArg σ hz.1,hd.comp 0 hz.2.1,he⟩

/-- Smooth dependence of the corrected and translated velocity follows
from the jointly smooth family q(z,t) k(z,t)⁻¹ g(z). -/
private theorem correctedPlot
    (hinv : ContMDiff 𝓘(ℝ,L) 𝓘(ℝ,L) ∞ (fun k : H => k⁻¹))
    {r : Z → P} {u : Z → T} {ξ : Z → L} {g : Z → H}
    (hr : TangentPlot T W a r u)
    (hξ : TangentPlot L W a (fun _ : Z => (1 : H)) ξ)
    (hg : ContMDiffAt 𝓘(ℝ,W) 𝓘(ℝ,L) ∞ g a) :
    TangentPlot T W a (fun z => π.act (r z,g z))
      (fun z => rightD π (r z) (g z) (u z - fundamental π (r z) (ξ z))) := by
  obtain ⟨q,hq,hqv⟩ := hr
  obtain ⟨k,hk,hkv⟩ := hξ
  have hf : ContMDiffAt ((𝓘(ℝ,W)).prod (𝓘(ℝ,ℝ))) 𝓘(ℝ,W) ∞
      (fun x : Z × ℝ => x.1) (a,0) := contMDiff_fst (a,(0 : ℝ))
  let d : Z × ℝ → P := fun x => π.act (q x,(k x)⁻¹)
  have hd : ContMDiffAt ((𝓘(ℝ,W)).prod (𝓘(ℝ,ℝ))) 𝓘(ℝ,T) ∞ d (a,0) :=
    (π.regularAct (q (a,0),(k (a,0))⁻¹)).comp (a,0)
      (hq.prodMk ((hinv (k (a,0))).comp (a,0) hk))
  let c : Z × ℝ → P := fun x => π.act (d x,g x.1)
  have hc : ContMDiffAt ((𝓘(ℝ,W)).prod (𝓘(ℝ,ℝ))) 𝓘(ℝ,T) ∞ c (a,0) :=
    (π.regularAct (d (a,0),g a)).comp (a,0)
      (hd.prodMk (hg.comp (a,0) hf))
  refine ⟨c,hc,?_⟩
  filter_upwards [hqv,hkv] with z hqz hkz
  exact correctedCurve π hinv (g z) (q := fun t => q (z,t))
    (k := fun t => k (z,t)) (p := r z) (u := u z) (ξ := ξ z) hqz hkz

end Plots

/-- Principal frames cover P. In each frame the preceding curve
construction realizes precisely the velocity in the section formula. -/
private theorem smoothOfFormula
    (hinv : ContMDiff 𝓘(ℝ,L) 𝓘(ℝ,L) ∞ (fun k : H => k⁻¹))
    (A : P → T →L[ℝ] L) (hA : SmoothLieForm H A)
    (h : P → B →L[ℝ] T) (hf : SectionIdentity π A h) :
    SmoothLift T B π.proj (fun p v => h p v) := by
  intro W Z iW nW tZ cZ mZ a p b hp hb
  obtain ⟨U,σ,τ,hU,hs,hσ,hτ⟩ := π.frames (π.proj (p a))
  have hmem : ∀ᶠ z in 𝓝 a, π.proj (p z) ∈ U :=
    hp.continuousAt ((π.regularProj (p a)).continuousAt (hU.mem_nhds hs))
  have hsm : ∀ᶠ z in 𝓝 a,
      ContMDiffAt 𝓘(ℝ,B) 𝓘(ℝ,T) ∞ σ ((π.proj ∘ p) z) := by
    filter_upwards [hmem] with z hz
    exact (hσ (π.proj (p z)) hz).2.1
  have hsec := sectionPlot hb hsm
  have hvel := hA W Z a _ _ hsec
  have hg : ContMDiffAt 𝓘(ℝ,W) 𝓘(ℝ,L) ∞ (τ ∘ p) a :=
    (hτ (p a) hs).2.comp a hp
  obtain ⟨c,hc,hcv⟩ := correctedPlot π hinv hsec hvel hg
  refine ⟨c,hc,?_⟩
  filter_upwards [hmem,hcv] with z hz hcz
  have back := (hτ (p z) hz).1
  have he := hf U σ hU
    (fun s hsu => ⟨(hσ s hsu).1,(hσ s hsu).2.1⟩)
    (π.proj (p z)) hz (τ (p z)) (b z)
  rw [back] at he
  exact ⟨hcz.1.trans back,hcz.2.1,hcz.2.2.trans he.symm⟩

/-- The smooth section formula and right equivariance of principal
horizontal lifts. The group operation hypotheses express the Lie group
regularity. Reproduction and equivariance are the connection form laws.
The conclusion includes existence and uniqueness of the lift, the
formula on every smooth local section, joint smoothness on P ×_S TS,
and equivariance under every right translation. -/
theorem smoothSectionFormula
    (hmul : ContMDiff ((𝓘(ℝ,L)).prod (𝓘(ℝ,L))) 𝓘(ℝ,L) ∞
      (fun z : H × H => z.1 * z.2))
    (hinv : ContMDiff 𝓘(ℝ,L) 𝓘(ℝ,L) ∞ (fun k : H => k⁻¹))
    (A : P → T →L[ℝ] L) (hA : SmoothLieForm H A)
    (rep : ∀ (p : P) (ξ : L), A p (fundamental π p ξ) = ξ)
    (hAd : ∀ (p : P) (g : H) (u : T),
      A (π.act (p,g)) (rightD π p g u) =
        tangentD ℝ L L (fun k : H => g⁻¹ * k * g) 1 (A p u)) :
    (∃! h : P → B →L[ℝ] T, IsHorizontalLift π A h) ∧
    ∀ h : P → B →L[ℝ] T, IsHorizontalLift π A h →
      SectionIdentity π A h ∧
      SmoothLift T B π.proj (fun p v => h p v) ∧
      ∀ (p : P) (g : H) (v : B),
        h (π.act (p,g)) v = rightD π p g (h p v) := by
  refine ⟨existsUniqueLift π hmul A rep,?_⟩
  intro h hh
  have hr : ∀ (p : P) (g : H) (v : B),
      h (π.act (p,g)) v = rightD π p g (h p v) := by
    intro p g v
    refine uniqueValue π hmul A rep (hh (π.act (p,g)) v) ?_
    constructor
    · rw [rightProjects π, (hh p v).1]
    · rw [hAd, (hh p v).2, map_zero]
  have hf : SectionIdentity π A h := by
    intro U σ hU hσ s hs g v
    have ho : π.proj ∘ σ =ᶠ[𝓝 s] id := by
      filter_upwards [hU.mem_nhds hs] with t ht
      exact (hσ t ht).1
    have hp := sectionProjects π (hσ s hs).2 ho v
    have hc := corrected π A rep hp
    have he := uniqueValue π hmul A rep (hh (σ s) v) hc
    rw [hr, he]
  exact ⟨hf,smoothOfFormula π hinv A hA h hf,hr⟩

end NzLean.DifferentialGeometry.PrincipalHorizontalLiftFormula

end
