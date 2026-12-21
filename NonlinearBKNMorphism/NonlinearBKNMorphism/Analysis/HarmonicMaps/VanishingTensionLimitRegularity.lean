import NonlinearBKNMorphism.Analysis.HarmonicMaps.SemilinearTraceRegularity

/-! # Harmonicity of a first-derivative limit with vanishing tension

Li–Sheng, G-harmonic metrics and Higgs bundles, proof of Theorem 5.16,
line 1986. Take X to be the universal cover with its lifted metric, M to be
G/K with its symmetric-space metric, and the two actions to be the deck and
left translation actions. The local argument works for any smooth Riemannian
metrics represented by smooth orthonormal frames.

The conclusion uses the centered source and target charts of `C1Near`.
The coordinate Christoffel term is computed by the Koszul formula. The
compact-set bound is written with the squared intrinsic norm. The interior
regularity proof in `SemilinearTraceRegularity` uses rescaled difference
quotients and a quadratic touching test to give the elliptic bootstrap and
the classical equation directly. -/

set_option maxHeartbeats 2700000

noncomputable section
open Filter Set Metric TopologicalSpace ChartedSpace
open scoped Topology ContDiff

namespace ComplexFiberBundle.Analysis.HarmonicMaps
open LocalCompactness EllipticLimit

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
  {U : Set E} {W : Set F}

/-- Smoothness of the coordinate orthonormal frame and its dual coframe. -/
def SmoothOrthonormal (g : MovingFrame E ι U) : Prop :=
  ∀ x ∈ U, ∀ i, ContDiffAt ℝ ∞ (fun y => g.vec y i) x ∧
    ContDiffAt ℝ ∞ (fun y => g.co y i) x

/-- Directional derivative of the metric on constant coordinate vectors. -/
def metricVariation (g : MovingFrame E ι U) (x d u v : E) : ℝ :=
  ∑ i, (fderiv ℝ (fun y => g.co y i) x d u * g.co x i v +
    g.co x i u * fderiv ℝ (fun y => g.co y i) x d v)

/-- The Koszul formula in an orthonormal frame evaluates the coordinate
Levi-Civita connection on two constant coordinate vector fields. -/
def coordinateChristoffel (g : MovingFrame E ι U) (x u v : E) : E :=
  ∑ i, ((2 : ℝ)⁻¹ * (metricVariation g x u v (g.vec x i) +
    metricVariation g x v u (g.vec x i) - metricVariation g x (g.vec x i) u v)) • g.vec x i

/-- The first-order right hand side of the harmonic-map equation. -/
def harmonicRhs (g : MovingFrame E ι U) (h : MovingFrame F κ W) (p : JetSpace E F) : F :=
  ∑ i, (p.2.2 (coordinateChristoffel g p.1 (g.vec p.1 i) (g.vec p.1 i)) -
    coordinateChristoffel h p.2.1 (p.2.2 (g.vec p.1 i)) (p.2.2 (g.vec p.1 i)))

/-- Trace of the covariant Hessian in source and target coordinates. -/
def coordinateTension (g : MovingFrame E ι U) (h : MovingFrame F κ W)
    (f : E → F) (x : E) : F :=
  secondTrace (g.vec x) f x - harmonicRhs g h (phase f x)

section Smoothness
variable {D B : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup B] [NormedSpace ℝ B]

private theorem smoothSum {a : D} {f : ι → D → B} (hf : ∀ i, ContDiffAt ℝ ∞ (f i) a) :
    ContDiffAt ℝ ∞ (fun x => ∑ i, f i x) a := by
  classical
  have aux (s : Finset ι) : ContDiffAt ℝ ∞ (fun x => ∑ i ∈ s, f i x) a := by
    induction s using Finset.induction_on with
    | empty => simpa using (show ContDiffAt ℝ ∞ (fun _ : D => (0 : B)) a from contDiffAt_const)
    | @insert i s hi ih =>
      simp only [Finset.sum_insert hi]
      exact (hf i).add ih
  exact aux Finset.univ

private theorem variationSmooth {g : MovingFrame E ι U} (hg : SmoothOrthonormal g)
    {a : D} {x d u v : D → E} (hi : x a ∈ U) (hx : ContDiffAt ℝ ∞ x a)
    (hd : ContDiffAt ℝ ∞ d a) (hu : ContDiffAt ℝ ∞ u a) (hv : ContDiffAt ℝ ∞ v a) :
    ContDiffAt ℝ ∞ (fun z => metricVariation g (x z) (d z) (u z) (v z)) a := by
  unfold metricVariation
  apply smoothSum
  intro i
  have h := (hg _ hi i).2
  have hc := h.comp a hx
  have hdc := ((smoothD h).comp a hx).clm_apply hd
  exact ((hdc.clm_apply hu).mul (hc.clm_apply hv)).add
    ((hc.clm_apply hu).mul (hdc.clm_apply hv))

private theorem christoffelSmooth {g : MovingFrame E ι U} (hg : SmoothOrthonormal g)
    {a : D} {x u v : D → E} (hi : x a ∈ U) (hx : ContDiffAt ℝ ∞ x a)
    (hu : ContDiffAt ℝ ∞ u a) (hv : ContDiffAt ℝ ∞ v a) :
    ContDiffAt ℝ ∞ (fun z => coordinateChristoffel g (x z) (u z) (v z)) a := by
  unfold coordinateChristoffel
  apply smoothSum
  intro i
  have hw := (hg _ hi i).1.comp a hx
  have h₁ := variationSmooth hg hi hx hu hv hw
  have h₂ := variationSmooth hg hi hx hv hu hw
  have h₃ := variationSmooth hg hi hx hw hu hv
  have hc : ContDiffAt ℝ ∞ (fun _ : D => (2 : ℝ)⁻¹) a := contDiffAt_const
  exact (hc.mul ((h₁.add h₂).sub h₃)).smul hw

private theorem rhsSmooth {g : MovingFrame E ι U} {h : MovingFrame F κ W}
    (hg : SmoothOrthonormal g) (hh : SmoothOrthonormal h) {p : JetSpace E F}
    (hx : p.1 ∈ U) (hy : p.2.1 ∈ W) : ContDiffAt ℝ ∞ (harmonicRhs g h) p := by
  have h₁ : ContDiffAt ℝ ∞ (fun z : JetSpace E F => z.1) p :=
    (ContinuousLinearMap.fst ℝ E (F × (E →L[ℝ] F))).contDiff.contDiffAt
  have hs : ContDiffAt ℝ ∞ (fun z : JetSpace E F => z.2) p :=
    (ContinuousLinearMap.snd ℝ E (F × (E →L[ℝ] F))).contDiff.contDiffAt
  have h₂ : ContDiffAt ℝ ∞ (fun z : JetSpace E F => z.2.1) p :=
    (ContinuousLinearMap.fst ℝ F (E →L[ℝ] F)).contDiff.contDiffAt.comp p hs
  have h₃ : ContDiffAt ℝ ∞ (fun z : JetSpace E F => z.2.2) p :=
    (ContinuousLinearMap.snd ℝ F (E →L[ℝ] F)).contDiff.contDiffAt.comp p hs
  unfold harmonicRhs
  apply smoothSum
  intro i
  have hv := (hg _ hx i).1.comp p h₁
  have hw := h₃.clm_apply hv
  exact (h₃.clm_apply (christoffelSmooth hg hx h₁ hv hv)).sub
    (christoffelSmooth hh hy h₂ hw hw)

end Smoothness

private theorem constantFrame {g : MovingFrame E ι U} (hg : SmoothOrthonormal g)
    {S : Set E} (hs : IsOpen S) (hi : S ⊆ U) :
    MovingFrames S g.vec (fun _ => g.vec) := by
  refine ⟨fun x hx i => (hg _ (hi hx) i).1,?_,?_⟩
  · intro i x hx
    have r := (hg x (hi hx) i).1
    refine ⟨fderiv ℝ (fun y => g.vec y i) x,?_⟩
    intro s z hsz hz
    exact ⟨(hz.eventually (hs.mem_nhds hx)).mono fun k hk =>
      (hg _ (hi hk) i).1.differentiableAt (by norm_num),
      r.continuousAt.tendsto.comp hz,(smoothD r).continuousAt.tendsto.comp hz⟩
  · intro x hx s z d v hsz hz hd
    refine ⟨fun k i => g.co (z k) i (d k),fun i => g.co x i v,?_,?_⟩
    · intro i
      exact applyLim ((hg _ (hi hx) i).2.continuousAt.tendsto.comp hz) hd
    · filter_upwards [hz.eventually (hs.mem_nhds hx)] with k hk
      exact g.expand _ (hi hk) _

private theorem uniformPath {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    {S : Set E} {u : ℕ → E → B} {f : E → B} (hu : SeqUniformOn S u f)
    {x : E} (hx : S ∈ 𝓝 x) (hf : ContinuousAt f x)
    {s : ℕ → ℕ} {z : ℕ → E} (hs : Tendsto s atTop atTop) (hz : Tendsto z atTop (𝓝 x)) :
    Tendsto (fun k => u (s k) (z k)) atTop (𝓝 (f x)) := by
  have h : Tendsto (fun k => u (s k) (z k) - f (z k)) atTop (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    obtain ⟨N,hN⟩ := hu (ε/2) (half_pos hε)
    filter_upwards [hs.eventually (eventually_ge_atTop N),hz.eventually hx] with k hk hk'
    rw [dist_zero_right]
    apply lt_of_le_of_lt _ (half_lt_self hε)
    exact hN _ hk _ hk'
  have ht := h.add (hf.tendsto.comp hz)
  rw [zero_add] at ht
  exact ht.congr' (Eventually.of_forall fun k => sub_add_cancel _ _)

variable {X M : Type*} [TopologicalSpace X] [TopologicalSpace M]
  [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]

private theorem chartLimit {e : OpenPartialHomeomorph X E} {d : OpenPartialHomeomorph M F}
    {w : ℕ → X → M} {v : X → M} {x : X} (he : x ∈ e.source) (hd : v x ∈ d.source)
    (hc : C1Near e d (e x) w v) : Tendsto (fun n => w n x) atTop (𝓝 (v x)) := by
  obtain ⟨R,hR,_,_,⟨N,hN⟩,hu,_,hf⟩ := hc
  have hx : e x ∈ ball (e x) R := mem_ball_self hR
  have h := uniformPath hu (ball_mem_nhds _ hR) (hf _ hx).1.continuousAt
    (s := id) (z := fun _ => e x) tendsto_id tendsto_const_nhds
  change Tendsto (fun n => d (w n (e.symm (e x)))) atTop (𝓝 (d (v (e.symm (e x))))) at h
  rw [e.left_inv he] at h
  have ht := (d.symm.continuousAt (d.map_source hd)).tendsto.comp h
  rw [d.left_inv hd] at ht
  refine ht.congr' (eventually_atTop.mpr ⟨N,?_⟩)
  intro n hn
  have h' := hN n hn _ hx
  rw [e.left_inv he] at h'
  exact d.left_inv h'

/-- Local form of the limit theorem in any pair of charts witnessing the
first-derivative convergence. -/
theorem chart_regular_of_vanishing_tension
    {e : OpenPartialHomeomorph X E} {d : OpenPartialHomeomorph M F}
    (g : MovingFrame E ι e.target) (h : MovingFrame F κ d.target)
    (hg : SmoothOrthonormal g) (hh : SmoothOrthonormal h)
    {w : ℕ → X → M} {v : X → M} {a : E} (hc : C1Near e d a w v)
    (hsmooth : ∀ n z, z ∈ e.target → w n (e.symm z) ∈ d.source →
      ContDiffAt ℝ ∞ (chartRep e d (w n)) z)
    (hτ : ∀ K : Set X, K.Nonempty → IsCompact K → ∀ ε : ℝ, 0 < ε →
      ∀ᶠ n in atTop, ∀ z ∈ e.target, e.symm z ∈ K → w n (e.symm z) ∈ d.source →
        let f := chartRep e d (w n)
        let T := coordinateTension g h f z
        frameInner h.co (f z) T T ≤ ε ^ 2) :
    ContDiffAt ℝ ∞ (chartRep e d v) a ∧ coordinateTension g h (chartRep e d v) a = 0 := by
  letI : ProperSpace E := FiniteDimensional.proper ℝ E
  obtain ⟨R,hR,hi,hv,⟨N,hN⟩,hu,hdu,hf⟩ := hc
  let B := ball a R
  let u := fun n => chartRep e d (w n)
  let f := chartRep e d v
  have hB : IsOpen B := isOpen_ball
  have hfW (x : E) (hx : x ∈ B) : f x ∈ d.target := d.map_source (hv _ hx)
  have huW (n : ℕ) (hn : N ≤ n) (x : E) (hx : x ∈ B) : u n x ∈ d.target :=
    d.map_source (hN n hn _ hx)
  have paths : SmoothPaths B u f := by
    constructor
    intro x hx s z hs hz
    refine ⟨?_,uniformPath hu (hB.mem_nhds hx) (hf x hx).1.continuousAt hs hz⟩
    filter_upwards [hs.eventually (eventually_ge_atTop N),hz.eventually (hB.mem_nhds hx)] with k hk hk'
    exact (hsmooth (s k) (z k) (hi hk') (hN _ hk _ hk')).of_le (by norm_num)
  have dpaths (x : E) (hx : x ∈ B) (s : ℕ → ℕ) (z : ℕ → E)
      (hs : Tendsto s atTop atTop) (hz : Tendsto z atTop (𝓝 x)) :
      Tendsto (fun k => fderiv ℝ (u (s k)) (z k)) atTop (𝓝 (fderiv ℝ f x)) :=
    uniformPath hdu (hB.mem_nhds hx) (hf x hx).2 hs hz
  have hrhs (x : E) (hx : x ∈ B) : ContDiffAt ℝ ∞ (harmonicRhs g h) (phase f x) :=
    rhsSmooth hg hh (hi hx) (hfW x hx)
  have vanishes (x : E) (hx : x ∈ B) (s : ℕ → ℕ) (z : ℕ → E)
      (hs : Tendsto s atTop atTop) (hz : Tendsto z atTop (𝓝 x)) :
      Tendsto (fun k => coordinateTension g h (u (s k)) (z k)) atTop (𝓝 0) := by
    obtain ⟨r,hr,hsub⟩ := innerBall hB hx
    let K := e.symm '' closedBall x r
    have hcK : IsCompact K := (isCompact_closedBall x r).image_of_continuousOn
      (e.symm.continuousOn.mono (hsub.trans hi))
    have hnK : K.Nonempty := ⟨e.symm x,x,mem_closedBall_self hr.le,rfl⟩
    let T := fun k => coordinateTension g h (u (s k)) (z k)
    have hcomp (i : κ) : Tendsto (fun k => h.co (u (s k) (z k)) i (T k)) atTop (𝓝 0) := by
      apply Metric.tendsto_nhds.mpr
      intro ε hε
      filter_upwards [hs.eventually (hτ K hnK hcK (ε/2) (half_pos hε)),
        hs.eventually (eventually_ge_atTop N),hz.eventually (ball_mem_nhds x hr)] with k hk hk' hz'
      have hy : z k ∈ closedBall x r := ball_subset_closedBall hz'
      have hK : e.symm (z k) ∈ K := ⟨z k,hy,rfl⟩
      have ht : frameInner h.co (u (s k) (z k)) (T k) (T k) ≤ (ε/2)^2 :=
        hk _ (hi (hsub hy)) hK (hN _ hk' _ (hsub hy))
      have hle : (h.co (u (s k) (z k)) i (T k)) ^ 2 ≤
          frameInner h.co (u (s k) (z k)) (T k) (T k) := by
        unfold frameInner
        simpa only [pow_two] using Finset.single_le_sum
          (f := fun j => (h.co (u (s k) (z k)) j (T k)) ^ 2)
          (fun j _ => sq_nonneg _) (Finset.mem_univ i)
      rw [Real.dist_eq,sub_zero]
      apply lt_of_not_ge
      intro hlarge
      have hsq := pow_le_pow_left₀ hε.le hlarge 2
      rw [sq_abs] at hsq
      linarith only [hsq,hle,ht,pow_pos hε 2]
    have hvect (i : κ) : Tendsto (fun k => h.vec (u (s k) (z k)) i) atTop (𝓝 (h.vec (f x) i)) :=
      (hh _ (hfW x hx) i).1.continuousAt.tendsto.comp (paths.paths _ hx s z hs hz).2
    have ht : Tendsto (fun k => ∑ i, h.co (u (s k) (z k)) i (T k) • h.vec (u (s k) (z k)) i)
        atTop (𝓝 (∑ i : κ, (0 : ℝ) • h.vec (f x) i)) :=
      sumLim fun i => (hcomp i).smul (hvect i)
    simp only [zero_smul,Finset.sum_const_zero] at ht
    refine ht.congr' ?_
    filter_upwards [hs.eventually (eventually_ge_atTop N),hz.eventually (hB.mem_nhds hx)] with k hk hk'
    exact h.expand _ (huW _ hk _ hk') _
  have eq : Equation B g.vec (fun _ => g.vec) f u (harmonicRhs g h) := by
    refine ⟨hB,constantFrame hg hB hi,paths,hf,dpaths,hrhs,?_⟩
    intro x hx s z hs hz
    have hj : Tendsto (fun k => phase (u (s k)) (z k)) atTop (𝓝 (phase f x)) :=
      hz.prodMk_nhds ((paths.paths _ hx s z hs hz).2.prodMk_nhds (dpaths _ hx s z hs hz))
    have ht := (vanishes x hx s z hs hz).add ((hrhs _ hx).continuousAt.tendsto.comp hj)
    rw [zero_add] at ht
    exact ht.congr' (Eventually.of_forall fun k => sub_add_cancel _ _)
  obtain ⟨h₁,h₂⟩ := semilinear_regular eq (show a ∈ B from mem_ball_self hR)
  exact ⟨h₁,sub_eq_zero.mpr h₂⟩

/-- Smoothness, equivariance and vanishing tension for the first-derivative
limit. The group-theoretic assumptions of the paper enter through the
continuous action on the symmetric space. The argument does not require a
curvature sign or a choice of centralizing transformations. -/
theorem smooth_equivariant_of_vanishing_tension
    [ChartedSpace E X] [ChartedSpace F M] [T2Space M]
    {Γ G : Type*} [Group Γ] [Group G] [MulAction Γ X] [MulAction G M] [ContinuousConstSMul G M]
    (ρ : Γ →* G)
    (g : ∀ p : X, MovingFrame E ι (chartAt E p).target)
    (h : ∀ q : M, MovingFrame F κ (chartAt F q).target)
    (hg : ∀ p, SmoothOrthonormal (g p)) (hh : ∀ q, SmoothOrthonormal (h q))
    (w : ℕ → X → M) (v : X → M)
    (hsmooth : ∀ (n : ℕ) (p : X) (q : M) (z : E), z ∈ (chartAt E p).target →
      w n ((chartAt E p).symm z) ∈ (chartAt F q).source →
      ContDiffAt ℝ ∞ (chartRep (chartAt E p) (chartAt F q) (w n)) z)
    (heq : ∀ (n : ℕ) (γ : Γ) (x : X), w n (γ • x) = ρ γ • w n x)
    (hc : ∀ p : X, C1Near (chartAt E p) (chartAt F (v p)) (chartAt E p p) w v)
    (hτ : ∀ K : Set X, K.Nonempty → IsCompact K → ∀ ε : ℝ, 0 < ε →
      ∀ᶠ n in atTop, ∀ (p : X) (q : M) (z : E), z ∈ (chartAt E p).target →
        (chartAt E p).symm z ∈ K → w n ((chartAt E p).symm z) ∈ (chartAt F q).source →
        let f := chartRep (chartAt E p) (chartAt F q) (w n)
        let T := coordinateTension (g p) (h q) f z
        frameInner (h q).co (f z) T T ≤ ε ^ 2) :
    (∀ p : X, ContDiffAt ℝ ∞ (chartRep (chartAt E p) (chartAt F (v p)) v) (chartAt E p p)) ∧
    (∀ (γ : Γ) (x : X), v (γ • x) = ρ γ • v x) ∧
    ∀ p : X, coordinateTension (g p) (h (v p))
      (chartRep (chartAt E p) (chartAt F (v p)) v) (chartAt E p p) = 0 := by
  have pointwise (x : X) : Tendsto (fun n => w n x) atTop (𝓝 (v x)) :=
    chartLimit (mem_chart_source E x) (mem_chart_source F (v x)) (hc x)
  have equiv (γ : Γ) (x : X) : v (γ • x) = ρ γ • v x := by
    have hact : Continuous (fun y : M => ρ γ • y) := continuous_const_smul _
    have hl := (hact.tendsto (v x)).comp (pointwise x)
    exact tendsto_nhds_unique (pointwise (γ • x))
      (hl.congr' (Eventually.of_forall fun n => (heq n γ x).symm))
  have localResult (p : X) := chart_regular_of_vanishing_tension (g p) (h (v p))
    (hg p) (hh (v p)) (hc p) (fun n => hsmooth n p (v p))
    (fun K hK hcompact ε hε => (hτ K hK hcompact ε hε).mono fun n hn => hn p (v p))
  exact ⟨fun p => (localResult p).1,equiv,fun p => (localResult p).2⟩

end ComplexFiberBundle.Analysis.HarmonicMaps
end