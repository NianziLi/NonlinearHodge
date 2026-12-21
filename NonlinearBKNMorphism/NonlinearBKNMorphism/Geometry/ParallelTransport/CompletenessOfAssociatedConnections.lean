import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.ODE.PicardLindelof
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
import NonlinearBKNMorphism.Geometry.ParallelTransport.ProperHorizontalLift
import NonlinearBKNMorphism.Geometry.ParallelTransport.SmoothCompleteProducts

/-
Nonlinear Riemann–Hilbert correspondence, Lemma 3.14, line 1300,
with Definition 3.12 and the preceding remark identifying horizontal
lifts of (1,0)-connections with their real horizontal lifts.

The principal completeness result cited as Sontz (2015), Theorem 10.4,
is proved using local ODE existence and right translations. The associated
bundle has smooth product frames coming from local principal sections.
These frames give a smooth choice of representatives and allow us to prove
smoothness of the descended horizontal splitting in manifold coordinates.
Completeness uses the project's ProperHorizontalLift.LiftTo. Smooth paths
are represented by maps smooth at every point of the closed unit interval,
and the lift equation uses derivatives within that interval.
-/

noncomputable section

namespace NzLean.HolomorphicConnections.Lemma314

open Set Filter
open scoped Manifold ContDiff Topology NNReal
open NonlinearHodge NonlinearHodge.PaperGeometry

set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6
set_option maxHeartbeats 2700000

universe u

/-- Local integration of the time-dependent equation in a fiber chart. -/
private theorem neighborhoodSolution
    {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U] [CompleteSpace U]
    {W : ℝ → U → U} {a : ℝ} {z₀ : U}
    (hw : ContDiffAt ℝ 1 (Function.uncurry W) (a,z₀)) :
    ∃ z : ℝ → U, z a = z₀ ∧ ∀ᶠ t in 𝓝 a, HasDerivAt z (W t (z t)) t := by
  have localLip : ∃ K : ℝ≥0, ∃ N ∈ 𝓝 (a,z₀),
      LipschitzOnWith K (Function.uncurry W) N := by
    apply hw.exists_lipschitzOnWith
  obtain ⟨K,N,hN,hK⟩ := localLip
  let L : ℝ≥0 := ⟨‖W a z₀‖ + 1, add_nonneg (norm_nonneg _) zero_le_one⟩
  have hL : ‖Function.uncurry W (a,z₀)‖ < (L : ℝ) :=
    lt_add_of_pos_right _ zero_lt_one
  have hLp : 0 < (L : ℝ) := lt_of_le_of_lt (norm_nonneg _) hL
  have near : {q : ℝ × U | ‖Function.uncurry W q‖ < (L : ℝ)} ∈ 𝓝 (a,z₀) :=
    hw.continuousAt.norm (Iio_mem_nhds hL)
  obtain ⟨r,hr,hball⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (inter_mem hN near)
  let d := min r (r / (L : ℝ))
  have hd : 0 < d := lt_min hr (div_pos hr hLp)
  have hdr : d ≤ r := min_le_left _ _
  let R : ℝ≥0 := ⟨r,hr.le⟩
  have hscale : (L : ℝ) * d ≤ (R : ℝ) := by
    change (L : ℝ) * d ≤ r
    rw [mul_comm]
    exact (le_div_iff₀ hLp).mp (min_le_right _ _)
  let τ : Icc (a-d) (a+d) := ⟨a,by constructor <;> linarith only [hd]⟩
  have inside (t : ℝ) (ht : t ∈ Icc (a-d) (a+d)) (x : U)
      (hx : x ∈ Metric.closedBall z₀ r) :
      (t,x) ∈ N ∩ {q : ℝ × U | ‖Function.uncurry W q‖ < (L : ℝ)} := by
    apply hball
    change dist (t,x) (a,z₀) ≤ r
    rw [Prod.dist_eq, max_le_iff]
    refine ⟨?_,hx⟩
    change dist t a ≤ r
    rw [Real.dist_eq, abs_le]
    constructor <;> linarith only [ht.1,ht.2,hdr]
  have lip (t : ℝ) (ht : t ∈ Icc (a-d) (a+d)) :
      LipschitzOnWith K (W t) (Metric.closedBall z₀ r) := by
    intro x hx y hy
    have hxy := hK (inside t ht x hx).1 (inside t ht y hy).1
    simpa [Prod.edist_eq] using hxy
  have ct (x : U) (hx : x ∈ Metric.closedBall z₀ r) :
      ContinuousOn (fun t => W t x) (Icc (a-d) (a+d)) := by
    have hc : ContinuousOn (fun t : ℝ => (t,x)) (Icc (a-d) (a+d)) :=
      (continuous_id.prodMk continuous_const).continuousOn
    exact hK.continuousOn.comp hc (fun t ht => (inside t ht x hx).1)
  have bd (t : ℝ) (ht : t ∈ Icc (a-d) (a+d)) (x : U)
      (hx : x ∈ Metric.closedBall z₀ r) : ‖W t x‖ ≤ (L : ℝ) :=
    le_of_lt (inside t ht x hx).2
  have e₁ : a+d-a = d := by linarith
  have e₂ : a-(a-d) = d := by linarith
  have pic : IsPicardLindelof W τ z₀ R 0 L K := by
    refine ⟨lip,ct,bd,?_⟩
    simpa [τ,e₁,e₂] using hscale
  obtain ⟨z,hz,hz'⟩ := pic.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  refine ⟨z,hz,?_⟩
  filter_upwards [Ioo_mem_nhds (sub_lt_self a hd) (lt_add_of_pos_right a hd)] with t ht
  exact (hz' t ⟨ht.1.le,ht.2.le⟩).hasDerivAt (Icc_mem_nhds ht.1 ht.2)

/-- A time neighborhood admitting lifts uniformly over each initial
fiber suffices to continue lifts across the closed unit interval. -/
private theorem patchInterval
    {E P S : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace P] [ChartedSpace E P]
    (pr : P → S) (γ : ℝ → S) (v : ℝ → P → ℝ →L[ℝ] E)
    (loc : ∀ a ∈ unitInterval, ∃ d : ℝ, 0 < d ∧
      ∀ l r : ℝ, 0 ≤ l → l ≤ r → r ≤ 1 → a-d < l → r < a+d →
        ∀ p : P, pr p = γ l →
          ProperHorizontalLift.LiftTo (I := 𝓘(ℝ,E)) pr γ v l r p)
    (p : P) (hp : pr p = γ 0) :
    ProperHorizontalLift.LiftTo (I := 𝓘(ℝ,E)) pr γ v 0 1 p := by
  let R := {t : ℝ | 0 ≤ t ∧ t ≤ 1 ∧
    ProperHorizontalLift.LiftTo (I := 𝓘(ℝ,E)) pr γ v 0 t p}
  obtain ⟨d₀,hd₀,start⟩ := loc 0 ⟨le_rfl,zero_le_one⟩
  have zero : 0 ∈ R := by
    refine ⟨le_rfl,zero_le_one,start 0 0 le_rfl le_rfl zero_le_one ?_ ?_ p hp⟩ <;>
      linarith only [hd₀]
  have hn : R.Nonempty := ⟨0,zero⟩
  have hb : BddAbove R := ⟨1,fun _ ht => ht.2.1⟩
  let m := sSup R
  have hm₀ : 0 ≤ m := le_csSup hb zero
  have hm₁ : m ≤ 1 := csSup_le hn (fun _ ht => ht.2.1)
  obtain ⟨d,hd,step⟩ := loc m ⟨hm₀,hm₁⟩
  have prev : ∃ l ∈ R, m-d < l := by
    by_contra h
    have hle : m ≤ m-d :=
      csSup_le hn (fun l hl => le_of_not_gt (fun hlt => h ⟨l,hl,hlt⟩))
    linarith only [hle,hd]
  obtain ⟨l,hl,hlo⟩ := prev
  have hlm : l ≤ m := le_csSup hb hl
  have grow (r : ℝ) (hmr : m ≤ r) (hr : r ≤ 1) (hri : r < m+d) : r ∈ R := by
    have hlr := hlm.trans hmr
    refine ⟨hm₀.trans hmr,hr,?_⟩
    exact ProperHorizontalLift.liftTo_trans (I := 𝓘(ℝ,E)) pr γ v hl.1 hlr hl.2.2
      (step l r hl.1 hlr hr hlo hri)
  by_cases h : 1 < m+d
  · exact (grow 1 hm₁ le_rfl h).2.2
  · have hu : m+d ≤ 1 := le_of_not_gt h
    have hnext := grow (m+d/2) (by linarith only [hd])
      (by linarith only [hd,hu]) (by linarith only [hd])
    have hle : m+d/2 ≤ m := le_csSup hb hnext
    linarith only [hle,hd]

section Calculus

variable {C D H M N Z : Type*}
  [NormedAddCommGroup C] [NormedSpace ℝ C]
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup H] [NormedSpace ℝ H]
  [TopologicalSpace M] [ChartedSpace C M]
  [TopologicalSpace N] [ChartedSpace D N]
  [TopologicalSpace Z] [ChartedSpace H Z]

private theorem sliceDifferentiable {q : M × N → Z}
    (hq : ContMDiff ((𝓘(ℝ,C)).prod (𝓘(ℝ,D))) 𝓘(ℝ,H) ∞ q)
    (p : M) (y : N) :
    MDifferentiableAt 𝓘(ℝ,C) 𝓘(ℝ,H) (fun r => q (r,y)) p := by
  have hi : MDifferentiableAt 𝓘(ℝ,C) ((𝓘(ℝ,C)).prod (𝓘(ℝ,D)))
      (fun r : M => (r,y)) p :=
    mdifferentiableAt_id.prodMk mdifferentiableAt_const
  exact ((hq (p,y)).mdifferentiableAt (by simp)).comp p hi

private theorem chainApply {f : M → N} {g : N → Z} {k : M → Z} {p : M}
    (hf : MDifferentiableAt 𝓘(ℝ,C) 𝓘(ℝ,D) f p)
    (hg : MDifferentiableAt 𝓘(ℝ,D) 𝓘(ℝ,H) g (f p))
    (he : g ∘ f = k) (v : C) :
    mfderiv 𝓘(ℝ,D) 𝓘(ℝ,H) g (f p) (mfderiv 𝓘(ℝ,C) 𝓘(ℝ,D) f p v) =
      mfderiv 𝓘(ℝ,C) 𝓘(ℝ,H) k p v := by
  subst k
  exact (congrArg (fun L : C →L[ℝ] H => L v) (mfderiv_comp p hg hf)).symm

private theorem sameVelocity {c : ℝ → M} {t : ℝ} {d e : ℝ →L[ℝ] C}
    (hd : HasMFDerivAt 𝓘(ℝ,ℝ) 𝓘(ℝ,C) c t d) (he : d 1 = e 1) :
    HasMFDerivAt 𝓘(ℝ,ℝ) 𝓘(ℝ,C) c t e := by
  have eq : d = e := by
    apply ContinuousLinearMap.ext
    intro r
    calc
      d r = d (r • (1 : ℝ)) := by rw [smul_eq_mul,mul_one]
      _ = r • d 1 := map_smul d r 1
      _ = r • e 1 := by rw [he]
      _ = e (r • (1 : ℝ)) := (map_smul e r 1).symm
      _ = e r := by rw [smul_eq_mul,mul_one]
  rw [← eq]
  exact hd

/-- Joint smoothness of the family of quotient maps obtained by varying
both the principal chart coordinate and the fiber representative. -/
private theorem regularFamily
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {p : W → M} {y : H → N} {q : M × N → Z} {k : Z → H}
    {a : H} {w : W}
    (hp : ContMDiffAt 𝓘(ℝ,W) 𝓘(ℝ,C) ∞ p w)
    (hy : ContMDiffAt 𝓘(ℝ,H) 𝓘(ℝ,D) ∞ y a)
    (hq : ContMDiff ((𝓘(ℝ,C)).prod (𝓘(ℝ,D))) 𝓘(ℝ,H) ∞ q)
    (hk : ContMDiffAt 𝓘(ℝ,H) 𝓘(ℝ,H) ∞ k (q (p w,y a))) :
    ContDiffAt ℝ ∞ (fun z : H × W => k (q (p z.2,y z.1))) (a,w) := by
  have h₁ : ContMDiffAt 𝓘(ℝ,H × W) 𝓘(ℝ,H) ∞
      (Prod.fst : H × W → H) (a,w) :=
    contMDiffAt_iff_contDiffAt.mpr contDiff_fst.contDiffAt
  have h₂ : ContMDiffAt 𝓘(ℝ,H × W) 𝓘(ℝ,W) ∞
      (Prod.snd : H × W → W) (a,w) :=
    contMDiffAt_iff_contDiffAt.mpr contDiff_snd.contDiffAt
  have hpair : ContMDiffAt 𝓘(ℝ,H × W) ((𝓘(ℝ,C)).prod (𝓘(ℝ,D))) ∞
      (fun z : H × W => (p z.2,y z.1)) (a,w) :=
    (hp.comp (a,w) h₂).prodMk (hy.comp (a,w) h₁)
  apply contMDiffAt_iff_contDiffAt.mp
  exact hk.comp (a,w) ((hq (p w,y a)).comp (a,w) hpair)

/-- The derivative of a coordinate expression of a composition of three
maps, with normed spaces at the two ends. -/
private theorem coordinateDerivative
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {l : W → M} {q : M → Z} {k : Z → H} {w : W}
    (hl : MDifferentiableAt 𝓘(ℝ,W) 𝓘(ℝ,C) l w)
    (hq : MDifferentiableAt 𝓘(ℝ,C) 𝓘(ℝ,H) q (l w))
    (hk : MDifferentiableAt 𝓘(ℝ,H) 𝓘(ℝ,H) k (q (l w))) (v : W) :
    fderiv ℝ (fun z => k (q (l z))) w v =
      mfderiv 𝓘(ℝ,H) 𝓘(ℝ,H) k (q (l w))
        (mfderiv 𝓘(ℝ,C) 𝓘(ℝ,H) q (l w)
          (mfderiv 𝓘(ℝ,W) 𝓘(ℝ,C) l w v)) := by
  let dl : W →L[ℝ] C := mfderiv 𝓘(ℝ,W) 𝓘(ℝ,C) l w
  let dq : C →L[ℝ] H := mfderiv 𝓘(ℝ,C) 𝓘(ℝ,H) q (l w)
  let dk : H →L[ℝ] H := mfderiv 𝓘(ℝ,H) 𝓘(ℝ,H) k (q (l w))
  have heq : fderiv ℝ (fun z : W => k (q (l z))) w = dk.comp (dq.comp dl) := by
    apply HasFDerivAt.fderiv
    exact hasMFDerivAt_iff_hasFDerivAt.mp
      (hk.hasMFDerivAt.comp w (hq.hasMFDerivAt.comp w hl.hasMFDerivAt))
  exact congrArg (fun L : W →L[ℝ] H => L v) heq

end Calculus

/-- Differentiate in the principal variable and evaluate on a smoothly
varying graph vector. The parameter and base velocity vary jointly. -/
private theorem smoothGraphDerivative
    {B U F : Type*}
    [NormedAddCommGroup B] [NormedSpace ℝ B]
    [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {φ : F → B × U → F} {w : F → B × U}
    {A : B × U → B →L[ℝ] U} {a : F}
    (hφ : ContDiffAt ℝ ∞ (Function.uncurry φ) (a,w a))
    (hw : ContDiffAt ℝ ∞ w a)
    (hA : ContDiffAt ℝ ∞ A (w a)) (u : B) :
    ContDiffAt ℝ ∞ (fun t : F × B =>
      fderiv ℝ (φ t.1) (w t.1) (t.2,A (w t.1) t.2)) (a,u) := by
  have htop : (∞ : WithTop ℕ∞) + 1 ≤ ∞ :=
    WithTop.coe_le_coe.mpr (show (⊤ : ℕ∞) + 1 ≤ ⊤ from le_top)
  have hd : ContDiffAt ℝ ∞ (fun t => fderiv ℝ (φ t) (w t)) a :=
    ContDiffAt.fderiv (f := φ) (g := w) hφ hw htop
  have hc : ContDiffAt ℝ ∞ (A ∘ w) a := ContDiffAt.comp a hA hw
  have hf : ContDiffAt ℝ ∞ (Prod.fst : F × B → F) (a,u) :=
    contDiff_fst.contDiffAt
  have hg : ContDiffAt ℝ ∞ (Prod.snd : F × B → B) (a,u) :=
    contDiff_snd.contDiffAt
  have hdf : ContDiffAt ℝ ∞
      (fun t : F × B => fderiv ℝ (φ t.1) (w t.1)) (a,u) := by
    change ContDiffAt ℝ ∞
      ((fun t : F => fderiv ℝ (φ t) (w t)) ∘ (Prod.fst : F × B → F)) (a,u)
    exact ContDiffAt.comp (a,u) hd hf
  have hcf : ContDiffAt ℝ ∞ ((A ∘ w) ∘ (Prod.fst : F × B → F)) (a,u) :=
    ContDiffAt.comp (a,u) hc hf
  exact hdf.clm_apply (hg.prodMk (hcf.clm_apply hg))

/-- Smooth principal bundle data in submersion charts. Right translation
is smooth and simply transitive on each fiber. An adapted chart at one
point of each fiber suffices because its translates cover that fiber. -/
structure SmoothPrincipal (B U E S G P : Type*)
    [NormedAddCommGroup B] [NormedSpace ℝ B]
    [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace S] [ChartedSpace B S]
    [TopologicalSpace G] [ChartedSpace U G] [Group G]
    [TopologicalSpace P] [ChartedSpace E P] where
  proj : P → S
  smoothProj : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,B) ∞ proj
  right : G → P → P
  smoothRight : ContMDiff ((𝓘(ℝ,E)).prod (𝓘(ℝ,U))) 𝓘(ℝ,E) ∞
    (fun z : P × G => right z.2 z.1)
  right_one : ∀ p, right 1 p = p
  right_mul : ∀ g h p, right h (right g p) = right (g*h) p
  over : ∀ g p, proj (right g p) = proj p
  torsor : ∀ p p', proj p = proj p' → ∃! g : G, right g p = p'
  base : S → OpenPartialHomeomorph S B
  total : S → OpenPartialHomeomorph P (B × U)
  center : ∀ b, b ∈ (base b).source
  covers : ∀ b, ∃ z : U, (base b b,z) ∈ (total b).target
  baseSmooth : ∀ b s, s ∈ (base b).source →
    ContMDiffAt 𝓘(ℝ,B) 𝓘(ℝ,B) ∞ (base b) s
  baseInverse : ∀ b w, w ∈ (base b).target →
    ContMDiffAt 𝓘(ℝ,B) 𝓘(ℝ,B) ∞ (base b).symm w
  totalSmooth : ∀ b p, p ∈ (total b).source →
    ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,B × U) ∞ (total b) p
  totalInverse : ∀ b w, w ∈ (total b).target →
    ContMDiffAt 𝓘(ℝ,B × U) 𝓘(ℝ,E) ∞ (total b).symm w
  targetBase : ∀ b w, w ∈ (total b).target → w.1 ∈ (base b).target
  projects : ∀ (b s : S) (z : U), s ∈ (base b).source →
    (base b s,z) ∈ (total b).target → proj ((total b).symm (base b s,z)) = s

section Geometry

variable {B U E S G P : Type*}
  [NormedAddCommGroup B] [NormedSpace ℝ B]
  [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace S] [ChartedSpace B S]
  [TopologicalSpace G] [ChartedSpace U G] [Group G]
  [TopologicalSpace P] [ChartedSpace E P]

/-- A principal connection in the horizontal splitting convention.
Its smoothness is expressed by the graph coefficient in adapted real
coordinates. -/
structure PrincipalForm (D : SmoothPrincipal B U E S G P) where
  horizontal : P → B →L[ℝ] E
  splits : ∀ (p : P) (v : B),
    mfderiv 𝓘(ℝ,E) 𝓘(ℝ,B) D.proj p (horizontal p v) = v
  invariant : ∀ (g : G) (p : P) (v : B),
    mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) (D.right g) p (horizontal p v) = horizontal (D.right g p) v
  coeff : S → B × U → B →L[ℝ] U
  regular : ∀ b w, w ∈ (D.total b).target → ContDiffAt ℝ ∞ (coeff b) w
  graph : ∀ (b s : S) (z : U), s ∈ (D.base b).source →
    (D.base b s,z) ∈ (D.total b).target → ∀ v : B,
      let w : B := mfderiv 𝓘(ℝ,B) 𝓘(ℝ,B) (D.base b) s v
      mfderiv 𝓘(ℝ,B × U) 𝓘(ℝ,E) (D.total b).symm (D.base b s,z)
        (w,coeff b (D.base b s,z) w) =
        horizontal ((D.total b).symm (D.base b s,z)) v

/-- The smooth associated bundle with its ordinary quotient convention.
The frames are the smooth local trivializations induced by local principal
sections σ(s) = (total b)⁻¹(base b s,z). On the whole fiber over each
s in O, the maps (s,y) ↦ q(σ(s),y) and x ↦ (proj x,ρ x) are inverse.
The forward map is smooth by smoothQ and the principal chart hypotheses.
The reverse map is smooth by smoothProj and the stated smoothness of ρ.
These conditions specify the smooth quotient structure independently of
any connection. -/
structure Associated (D : SmoothPrincipal B U E S G P) (V F Y X : Type*)
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace Y] [ChartedSpace V Y] [MulAction G Y]
    [TopologicalSpace X] [ChartedSpace F X] where
  proj : X → S
  smoothProj : ContMDiff 𝓘(ℝ,F) 𝓘(ℝ,B) ∞ proj
  q : P × Y → X
  smoothQ : ContMDiff ((𝓘(ℝ,E)).prod (𝓘(ℝ,V))) 𝓘(ℝ,F) ∞ q
  onto : Function.Surjective q
  orbit : ∀ (p : P) (y : Y) (p' : P) (y' : Y), q (p,y) = q (p',y') ↔
    ∃ g : G, D.right g p = p' ∧ g • y' = y
  over : ∀ p y, proj (q (p,y)) = D.proj p
  frames : ∀ b : S, ∃ (O : Set S) (z : U) (ρ : X → Y),
    IsOpen O ∧ b ∈ O ∧
    (∀ s ∈ O, s ∈ (D.base b).source ∧
      (D.base b s,z) ∈ (D.total b).target) ∧
    (∀ x : X, proj x ∈ O →
      ContMDiffAt 𝓘(ℝ,F) 𝓘(ℝ,V) ∞ ρ x ∧
      q ((D.total b).symm (D.base b (proj x),z),ρ x) = x) ∧
    (∀ s ∈ O, ∀ y : Y,
      ρ (q ((D.total b).symm (D.base b s,z),y)) = y)

variable {D : SmoothPrincipal B U E S G P}

/-- Solve the horizontal equation z' = Γ(s,z)s' in an adapted chart. -/
private theorem localPrincipal [CompleteSpace U]
    (A : PrincipalForm D) (γ : ℝ → S)
    (smooth : ∀ t ∈ unitInterval, ContMDiffAt 𝓘(ℝ,ℝ) 𝓘(ℝ,B) ∞ γ t)
    (a : ℝ) (ha : a ∈ unitInterval) :
    ∃ c : ℝ → P, ∀ᶠ t in 𝓝 a, t ∈ unitInterval →
      D.proj (c t) = γ t ∧ HasMFDerivAt 𝓘(ℝ,ℝ) 𝓘(ℝ,E) c t
        ((A.horizontal (c t)).comp (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,B) γ t)) := by
  let b := γ a
  let s : ℝ → B := fun t => D.base b (γ t)
  obtain ⟨z₀,hz₀⟩ := D.covers b
  have hs : ContDiffAt ℝ ∞ s a := by
    apply contMDiffAt_iff_contDiffAt.mp
    exact (D.baseSmooth b b (D.center b)).comp a (smooth a ha)
  let W : ℝ → U → U := fun t z =>
    A.coeff b (s t,z) (fderiv ℝ s t (1 : ℝ))
  have hW : ContDiffAt ℝ 1 (Function.uncurry W) (a,z₀) := by
    have hC1 : (1 : WithTop ℕ∞) ≤ ∞ := by simp
    have hC2 : (1 : WithTop ℕ∞) + 1 ≤ ∞ :=
      WithTop.coe_le_coe.mpr (show (1 : ℕ∞) + 1 ≤ ⊤ from le_top)
    have hs₁ : ContDiffAt ℝ 1 s a := hs.of_le hC1
    have hc : ContDiffAt ℝ 1 (A.coeff b) (s a,z₀) :=
      (A.regular b (s a,z₀) hz₀).of_le hC1
    have hds : ContDiffAt ℝ 1 (fderiv ℝ s) a :=
      ContDiffAt.fderiv_right hs hC2
    have hf : ContDiffAt ℝ 1 (Prod.fst : ℝ × U → ℝ) (a,z₀) :=
      contDiff_fst.contDiffAt
    have hg : ContDiffAt ℝ 1 (Prod.snd : ℝ × U → U) (a,z₀) :=
      contDiff_snd.contDiffAt
    have hsf : ContDiffAt ℝ 1 (s ∘ (Prod.fst : ℝ × U → ℝ)) (a,z₀) :=
      ContDiffAt.comp (a,z₀) hs₁ hf
    have hdf : ContDiffAt ℝ 1 (fderiv ℝ s ∘ (Prod.fst : ℝ × U → ℝ)) (a,z₀) :=
      ContDiffAt.comp (a,z₀) hds hf
    let pos : ℝ × U → B × U := fun q => (s q.1,q.2)
    have hp : ContDiffAt ℝ 1 pos (a,z₀) := hsf.prodMk hg
    have hcp : ContDiffAt ℝ 1 (A.coeff b ∘ pos) (a,z₀) :=
      ContDiffAt.comp (a,z₀) hc hp
    have h1 : ContDiffAt ℝ 1 (fun _ : ℝ × U => (1 : ℝ)) (a,z₀) :=
      contDiffAt_const
    have happ := hcp.clm_apply (hdf.clm_apply h1)
    exact happ
  obtain ⟨z,hz,hder⟩ := neighborhoodSolution hW
  let u : ℝ → B × U := fun t => (s t,z t)
  let c : ℝ → P := (D.total b).symm ∘ u
  have hu : ContinuousAt u a :=
    hs.continuousAt.prodMk hder.self_of_nhds.continuousAt
  have hua : u a ∈ (D.total b).target := by
    change (s a,z a) ∈ (D.total b).target
    rw [hz]
    exact hz₀
  have source : ∀ᶠ t in 𝓝 a, γ t ∈ (D.base b).source :=
    (smooth a ha).continuousAt ((D.base b).open_source.mem_nhds (D.center b))
  have target : ∀ᶠ t in 𝓝 a, u t ∈ (D.total b).target :=
    hu ((D.total b).open_target.mem_nhds hua)
  refine ⟨c,?_⟩
  filter_upwards [source,target,hder] with t ht htu hzt
  intro hI
  refine ⟨D.projects b (γ t) (z t) ht htu,?_⟩
  have dg := (smooth t hI).mdifferentiableAt (by simp)
  have de := (D.baseSmooth b (γ t) ht).mdifferentiableAt (by simp)
  let dγ : ℝ →L[ℝ] B := mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,B) γ t
  let db : B →L[ℝ] B := mfderiv 𝓘(ℝ,B) 𝓘(ℝ,B) (D.base b) (γ t)
  have ds : HasFDerivAt s (db.comp dγ) t :=
    hasMFDerivAt_iff_hasFDerivAt.mp (de.hasMFDerivAt.comp t dg.hasMFDerivAt)
  have du := hasMFDerivAt_iff_hasFDerivAt.mpr (ds.prodMk hzt.hasFDerivAt)
  have di := (D.totalInverse b (u t) htu).mdifferentiableAt (by simp)
  refine sameVelocity (c := c) (di.hasMFDerivAt.comp t du) ?_
  change mfderiv 𝓘(ℝ,B × U) 𝓘(ℝ,E) (D.total b).symm (u t)
      (db (dγ 1), (1 : ℝ) • A.coeff b (u t) (fderiv ℝ s t (1 : ℝ))) =
    A.horizontal (c t) (dγ 1)
  rw [one_smul,ds.fderiv]
  exact A.graph b (γ t) (z t) ht htu (dγ 1)

/-- The principal completeness fact used in Lemma 3.14. Translating a
single local solution gives the same existence interval for every
initial point in the fiber. -/
private theorem principalComplete [CompleteSpace U]
    (A : PrincipalForm D) (γ : ℝ → S)
    (smooth : ∀ t ∈ unitInterval, ContMDiffAt 𝓘(ℝ,ℝ) 𝓘(ℝ,B) ∞ γ t)
    (p : P) (hp : D.proj p = γ 0) :
    ProperHorizontalLift.LiftTo (I := 𝓘(ℝ,E)) D.proj γ
      (fun t r => (A.horizontal r).comp (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,B) γ t)) 0 1 p := by
  refine patchInterval (E := E) D.proj γ
    (fun t r => (A.horizontal r).comp (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,B) γ t)) ?_ p hp
  intro a ha
  obtain ⟨c,hc⟩ := localPrincipal A γ smooth a ha
  obtain ⟨d,hd,hdc⟩ := Metric.mem_nhds_iff.mp hc
  refine ⟨d,hd,?_⟩
  intro l r hl hlr hr hlo hhi y hy
  have seg (t : ℝ) (ht : t ∈ Icc l r) :
      D.proj (c t) = γ t ∧ HasMFDerivAt 𝓘(ℝ,ℝ) 𝓘(ℝ,E) c t
        ((A.horizontal (c t)).comp (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,B) γ t)) := by
    have hm : t ∈ Metric.ball a d := by
      rw [Metric.mem_ball,Real.dist_eq,abs_lt]
      constructor <;> linarith only [ht.1,ht.2,hlo,hhi]
    exact (hdc hm) ⟨hl.trans ht.1,ht.2.trans hr⟩
  obtain ⟨g,hg,_⟩ := D.torsor (c l) y ((seg l ⟨le_rfl,hlr⟩).1.trans hy.symm)
  refine ⟨D.right g ∘ c,hg,?_⟩
  intro t ht
  obtain ⟨he,dt⟩ := seg t ht
  refine ⟨(D.over g (c t)).trans he,?_⟩
  have dr : MDifferentiableAt 𝓘(ℝ,E) 𝓘(ℝ,E) (D.right g) (c t) :=
    sliceDifferentiable D.smoothRight (c t) g
  have dt' : HasMFDerivWithinAt 𝓘(ℝ,ℝ) 𝓘(ℝ,E) c (Icc l r) t
      ((A.horizontal (c t)).comp (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,B) γ t)) :=
    dt.hasMFDerivWithinAt
  apply (dr.hasMFDerivAt.comp_hasMFDerivWithinAt t dt').congr_mfderiv
  exact ContinuousLinearMap.ext fun w =>
    A.invariant g (c t) (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,B) γ t w)

variable {V F Y X : Type*}
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace Y] [ChartedSpace V Y] [MulAction G Y]
  [TopologicalSpace X] [ChartedSpace F X]

/-- Differentiating p ↦ q(p,y) restricts Dq to vectors (v,0). -/
def pushed (A : PrincipalForm D) (Q : Associated D V F Y X)
    (z : P × Y) : B →L[ℝ] F :=
  (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,F) (fun r => Q.q (r,z.2)) z.1).comp (A.horizontal z.1)

private theorem pushed_right (A : PrincipalForm D) (Q : Associated D V F Y X)
    (p : P) (y : Y) (g : G) (v : B) :
    pushed A Q (D.right g p,y) v = pushed A Q (p,g • y) v := by
  have eq : (fun r : P => Q.q (r,y)) ∘ D.right g =
      fun r : P => Q.q (r,g • y) := by
    funext r
    exact ((Q.orbit r (g • y) (D.right g r) y).2 ⟨g,rfl,rfl⟩).symm
  have dr : MDifferentiableAt 𝓘(ℝ,E) 𝓘(ℝ,E) (D.right g) p :=
    sliceDifferentiable D.smoothRight p g
  have dq := sliceDifferentiable Q.smoothQ (D.right g p) y
  change mfderiv 𝓘(ℝ,E) 𝓘(ℝ,F) (fun r => Q.q (r,y)) (D.right g p)
      (A.horizontal (D.right g p) v) =
    mfderiv 𝓘(ℝ,E) 𝓘(ℝ,F) (fun r => Q.q (r,g • y)) p (A.horizontal p v)
  rw [← A.invariant g p v]
  exact chainApply dr dq eq (A.horizontal p v)

/-- Descent of the principal horizontal map along the associated quotient. -/
def induced (A : PrincipalForm D) (Q : Associated D V F Y X)
    (x : X) : B →L[ℝ] F :=
  pushed A Q (Classical.choose (Q.onto x))

/-- The descended map has the required formula at every representative. -/
theorem induced_at (A : PrincipalForm D) (Q : Associated D V F Y X)
    (p : P) (y : Y) (v : B) :
    induced A Q (Q.q (p,y)) v =
      mfderiv 𝓘(ℝ,E) 𝓘(ℝ,F) (fun r => Q.q (r,y)) p (A.horizontal p v) := by
  let z : P × Y := Classical.choose (Q.onto (Q.q (p,y)))
  have hz : Q.q (z.1,z.2) = Q.q (p,y) := Classical.choose_spec (Q.onto (Q.q (p,y)))
  obtain ⟨g,hg,hy⟩ := (Q.orbit z.1 z.2 p y).1 hz
  change pushed A Q (z.1,z.2) v = pushed A Q (p,y) v
  calc
    _ = pushed A Q (z.1,g • y) v :=
      congrArg (fun w : Y => pushed A Q (z.1,w) v) hy.symm
    _ = pushed A Q (D.right g z.1,y) v := (pushed_right A Q z.1 y g v).symm
    _ = pushed A Q (p,y) v := congrArg (fun r : P => pushed A Q (r,y) v) hg

/-- The descended horizontal map splits the tangent projection. -/
theorem induced_splits (A : PrincipalForm D) (Q : Associated D V F Y X)
    (x : X) (v : B) :
    mfderiv 𝓘(ℝ,F) 𝓘(ℝ,B) Q.proj x (induced A Q x v) = v := by
  obtain ⟨⟨p,y⟩,rfl⟩ := Q.onto x
  have eq : Q.proj ∘ (fun r : P => Q.q (r,y)) = D.proj :=
    funext (fun r => Q.over r y)
  have df := (Q.smoothProj (Q.q (p,y))).mdifferentiableAt (by simp)
  rw [induced_at]
  exact (chainApply (sliceDifferentiable Q.smoothQ p y) df eq
    (A.horizontal p v)).trans (A.splits p v)

/-- A smooth real horizontal splitting. In a smooth chart e of X, the
coordinates of a point of the pullback of TS are (t,u), where t is the
coordinate of x and u is the base velocity in the fixed base chart at
the center. The coordinate expression of the horizontal map must be
smooth jointly in t and u. -/
structure RealConnection (Q : Associated D V F Y X) where
  horizontal : X → B →L[ℝ] F
  splits : ∀ (x : X) (v : B),
    mfderiv 𝓘(ℝ,F) 𝓘(ℝ,B) Q.proj x (horizontal x v) = v
  smooth : ∀ (e : OpenPartialHomeomorph X F) (a : F), a ∈ e.target →
    (∀ x ∈ e.source, ContMDiffAt 𝓘(ℝ,F) 𝓘(ℝ,F) ∞ e x) →
    (∀ t ∈ e.target, ContMDiffAt 𝓘(ℝ,F) 𝓘(ℝ,F) ∞ e.symm t) →
    ∃ L : F × B → F,
      (∀ u : B, ContDiffAt ℝ ∞ L (a,u)) ∧
      ∀ᶠ t in 𝓝 a, ∀ v : B,
        mfderiv 𝓘(ℝ,F) 𝓘(ℝ,F) e (e.symm t) (horizontal (e.symm t) v) =
          L (t,mfderiv 𝓘(ℝ,B) 𝓘(ℝ,B) (D.base (Q.proj (e.symm a)))
            (Q.proj (e.symm t)) v)

/-- The smooth real connection underlying the induced (1,0)-connection.
In an associated frame, the representative is ((total b)⁻¹(w(t)),ρ(e⁻¹(t))).
Holding its second component fixed while differentiating in the principal
chart gives the coordinate formula. Its smoothness follows from the
parameter-dependent Fréchet derivative and the smooth principal graph
coefficient. -/
def associatedConnection (A : PrincipalForm D) (Q : Associated D V F Y X) :
    RealConnection Q where
  horizontal := induced A Q
  splits := induced_splits A Q
  smooth := by
    intro e a ha he hi
    let c : F → X := e.symm
    let b : S := Q.proj (c a)
    obtain ⟨O,z,ρ,hO,hb,hpatch,hρ,_⟩ := Q.frames b
    let w : F → B × U := fun t => (D.base b (Q.proj (c t)),z)
    have hc : ContMDiffAt 𝓘(ℝ,F) 𝓘(ℝ,F) ∞ c a := hi a ha
    have hpc : ContMDiffAt 𝓘(ℝ,F) 𝓘(ℝ,B) ∞ (Q.proj ∘ c) a :=
      (Q.smoothProj (c a)).comp a hc
    have hwbase : ContDiffAt ℝ ∞ (D.base b ∘ (Q.proj ∘ c)) a :=
      contMDiffAt_iff_contDiffAt.mp ((D.baseSmooth b b (D.center b)).comp a hpc)
    have hz : ContDiffAt ℝ ∞ (fun _ : F => z) a := contDiffAt_const
    have hw : ContDiffAt ℝ ∞ w a := hwbase.prodMk hz
    have hy : ContMDiffAt 𝓘(ℝ,F) 𝓘(ℝ,V) ∞ (ρ ∘ c) a :=
      (hρ (c a) hb).1.comp a hc
    have hrep (t : F) (ht : Q.proj (c t) ∈ O) :
        Q.q ((D.total b).symm (w t),ρ (c t)) = c t :=
      (hρ (c t) ht).2
    have he₀ : ContMDiffAt 𝓘(ℝ,F) 𝓘(ℝ,F) ∞ e
        (Q.q ((D.total b).symm (w a),ρ (c a))) := by
      rw [hrep a hb]
      exact he (c a) (e.map_target ha)
    let φ : F → B × U → F := fun t r =>
      e (Q.q ((D.total b).symm r,ρ (c t)))
    have hφ : ContDiffAt ℝ ∞ (Function.uncurry φ) (a,w a) :=
      regularFamily (p := (D.total b).symm) (y := ρ ∘ c) (q := Q.q)
        (k := e) (a := a) (w := w a)
        (D.totalInverse b (w a) (hpatch b hb).2) hy Q.smoothQ he₀
    refine ⟨fun r : F × B => fderiv ℝ (φ r.1) (w r.1)
      (r.2,A.coeff b (w r.1) r.2),?_,?_⟩
    · exact smoothGraphDerivative (φ := φ) (w := w) (A := A.coeff b)
        hφ hw (A.regular b (w a) (hpatch b hb).2)
    · have near : ∀ᶠ t in 𝓝 a, Q.proj (c t) ∈ O :=
        hpc.continuousAt (hO.mem_nhds hb)
      filter_upwards [near,e.open_target.mem_nhds ha] with t ht hte
      intro v
      let p : P := (D.total b).symm (w t)
      let y : Y := ρ (c t)
      let u : B := mfderiv 𝓘(ℝ,B) 𝓘(ℝ,B) (D.base b) (Q.proj (c t)) v
      have hpair : Q.q (p,y) = c t := hrep t ht
      have hk : MDifferentiableAt 𝓘(ℝ,F) 𝓘(ℝ,F) e (Q.q (p,y)) := by
        rw [hpair]
        exact (he (c t) (e.map_target hte)).mdifferentiableAt (by simp)
      obtain ⟨hs,hwt⟩ := hpatch (Q.proj (c t)) ht
      have graphEq : mfderiv 𝓘(ℝ,B × U) 𝓘(ℝ,E) (D.total b).symm (w t)
          (u,A.coeff b (w t) u) = A.horizontal p v :=
        A.graph b (Q.proj (c t)) z hs hwt v
      have hdiff := coordinateDerivative (l := (D.total b).symm)
        (q := fun r : P => Q.q (r,y)) (k := e) (w := w t)
        ((D.totalInverse b (w t) hwt).mdifferentiableAt (by simp))
        (sliceDifferentiable Q.smoothQ p y) hk (u,A.coeff b (w t) u)
      rw [graphEq] at hdiff
      let T : X → F := fun r =>
        mfderiv 𝓘(ℝ,F) 𝓘(ℝ,F) e r (induced A Q r v)
      change T (c t) = fderiv ℝ (φ t) (w t) (u,A.coeff b (w t) u)
      refine (congrArg T hpair.symm).trans ?_
      change mfderiv 𝓘(ℝ,F) 𝓘(ℝ,F) e (Q.q (p,y))
        (induced A Q (Q.q (p,y)) v) = _
      rw [induced_at]
      exact hdiff.symm

/-- In every representative the smooth associated connection is precisely
the image of the principal horizontal lift with zero fiber velocity. -/
theorem associatedConnection_at (A : PrincipalForm D) (Q : Associated D V F Y X)
    (p : P) (y : Y) (v : B) :
    (associatedConnection A Q).horizontal (Q.q (p,y)) v =
      mfderiv 𝓘(ℝ,E) 𝓘(ℝ,F) (fun r => Q.q (r,y)) p (A.horizontal p v) :=
  induced_at A Q p y v

end Geometry

section Paper

local instance realModel (M : ComplexManifold.{u}) : NormedSpace ℝ M.model :=
  NormedSpace.restrictScalars ℝ ℂ M.model

/-- Lemma 3.14. A complex Lie group acts holomorphically on an arbitrary
complex manifold Y. The connection induced on the associated smooth
bundle admits a horizontal lift of every smooth base path through every
prescribed initial point over the entire closed interval. The derivative
uses the underlying smooth real connection according to the paper's
convention for (1,0)-connections. No compactness of Y is required. -/
theorem inducedConnection_complete
    {S G Y : ComplexManifold.{u}} [Group G.carrier]
    [MulAction G.carrier Y.carrier]
    {P X E F : Type u}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace P] [ChartedSpace E P] [IsManifold 𝓘(ℝ,E) ∞ P]
    [TopologicalSpace X] [ChartedSpace F X] [IsManifold 𝓘(ℝ,F) ∞ X]
    (_mulHol : MDifferentiable ((𝓘(ℂ,G.model)).prod (𝓘(ℂ,G.model)))
      𝓘(ℂ,G.model) (fun r : G.carrier × G.carrier => r.1 * r.2))
    (_invHol : MDifferentiable 𝓘(ℂ,G.model) 𝓘(ℂ,G.model)
      (fun g : G.carrier => g⁻¹))
    (_actionHol : MDifferentiable ((𝓘(ℂ,G.model)).prod (𝓘(ℂ,Y.model)))
      𝓘(ℂ,Y.model) (fun r : G.carrier × Y.carrier => r.1 • r.2))
    (D : SmoothPrincipal S.model G.model E S.carrier G.carrier P)
    (Q : Associated D Y.model F Y.carrier X)
    (A : PrincipalForm D) :
    ∀ γ : ℝ → S.carrier,
      (∀ t ∈ unitInterval, ContMDiffAt 𝓘(ℝ,ℝ) 𝓘(ℝ,S.model) ∞ γ t) →
      ∀ x₀ : X, Q.proj x₀ = γ 0 →
        ProperHorizontalLift.LiftTo (I := 𝓘(ℝ,F)) Q.proj γ
          (fun t x => ((associatedConnection A Q).horizontal x).comp
            (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,S.model) γ t)) 0 1 x₀ := by
  let hG : CompleteSpace G.model := FiniteDimensional.completeSpace ℂ G.model
  intro γ smooth x₀ hx₀
  obtain ⟨⟨p₀,y₀⟩,hrep⟩ := Q.onto x₀
  have hp₀ : D.proj p₀ = γ 0 :=
    (Q.over p₀ y₀).symm.trans ((congrArg Q.proj hrep).trans hx₀)
  obtain ⟨c,hc,hor⟩ := principalComplete A γ smooth p₀ hp₀
  -- Keep the fiber representative fixed throughout the principal lift.
  let qy : P → X := fun p => Q.q (p,y₀)
  refine ⟨qy ∘ c,(congrArg qy hc).trans hrep,?_⟩
  intro t ht
  obtain ⟨proj,deriv⟩ := hor t ht
  refine ⟨(Q.over (c t) y₀).trans proj,?_⟩
  have dq : MDifferentiableAt 𝓘(ℝ,E) 𝓘(ℝ,F) qy (c t) :=
    sliceDifferentiable Q.smoothQ (c t) y₀
  -- The chain rule within Icc includes both endpoints.
  apply (dq.hasMFDerivAt.comp_hasMFDerivWithinAt t deriv).congr_mfderiv
  exact ContinuousLinearMap.ext fun w =>
    (associatedConnection_at A Q (c t) y₀ (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,S.model) γ t w)).symm

end Paper

end NzLean.HolomorphicConnections.Lemma314

end
