import ComplexFiberBundle.Geometry.Energy.FlatFamilyTransport
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
Li–Sheng, Joint moduli spaces of stable Higgs bundles, Lemma 6.28.
In a D₀-parallel frame the connection form is the negative spatial
differential of transport from the center of the chart. Differentiating
the transport identity and commuting the two derivatives gives the
negative covariant derivative of the infinitesimal gauge transformation.
-/

noncomputable section
open Filter Set
open scoped Topology ContDiff Manifold

namespace ComplexFiberBundle.Geometry.Energy.GaugeVariation

set_option maxHeartbeats 2700000

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Commutation of parameter differentiation with the full spatial
Fréchet derivative, including differentiability of the velocity field. -/
private theorem mixedDerivative {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (T : V × ℝ → E) (x : V) (h : ContDiffAt ℝ ∞ T (x,0)) :
    ContDiffAt ℝ ∞ (fun y => deriv (fun t => T (y,t)) 0) x ∧
    HasDerivAt (fun t => fderiv ℝ (fun y => T (y,t)) x)
      (fderiv ℝ (fun y => deriv (fun t => T (y,t)) 0) x) 0 := by
  let L := (ContinuousLinearMap.id ℝ V).prod (0 : V →L[ℝ] ℝ)
  let e : V × ℝ := (0,1)
  let M := fderiv ℝ (fderiv ℝ T) (x,0)
  let ev : ((V × ℝ) →L[ℝ] E) →L[ℝ] E := ContinuousLinearMap.apply ℝ E e
  let pre : ((V × ℝ) →L[ℝ] E) →L[ℝ] (V →L[ℝ] E) :=
    (ContinuousLinearMap.compL ℝ V (V × ℝ) E).flip L
  let v (y : V) := deriv (fun t => T (y,t)) 0
  let A (t : ℝ) := fderiv ℝ (fun y => T (y,t)) x
  have h₁ : ContDiffAt ℝ 1 T (x,0) := h.of_le (by simp)
  have hn : ∀ᶠ p in 𝓝 (x,(0 : ℝ)), DifferentiableAt ℝ T p :=
    (h₁.eventually (by simp)).mono fun _ hp => hp.differentiableAt one_ne_zero
  have ds (t : ℝ) : HasFDerivAt (fun y : V => (y,t)) L x := by
    have hc : HasFDerivAt (fun _ : V => t) (0 : V →L[ℝ] ℝ) x := hasFDerivAt_const _ _
    exact (hasFDerivAt_id x).prodMk hc
  have dt (y : V) : HasDerivAt (fun t : ℝ => (y,t)) e 0 := by
    have hc : HasDerivAt (fun _ : ℝ => y) 0 0 := hasDerivAt_const _ _
    exact hc.prodMk (hasDerivAt_id (0 : ℝ))
  have hv : v =ᶠ[𝓝 x] (fun y => ev (fderiv ℝ T (y,0))) := by
    filter_upwards [(ds 0).continuousAt.eventually hn] with y hy
    exact (hy.hasFDerivAt.comp_hasDerivAt 0 (dt y)).deriv
  have ha : A =ᶠ[𝓝 (0 : ℝ)] (fun t => pre (fderiv ℝ T (x,t))) := by
    filter_upwards [(dt x).continuousAt.eventually hn] with t ht
    exact (ht.hasFDerivAt.comp x (ds t)).fderiv
  have hD : ContDiffAt ℝ ∞ (fderiv ℝ T) (x,0) := h.fderiv_right (by simp)
  have hd : HasFDerivAt (fderiv ℝ T) M (x,0) :=
    (hD.differentiableAt (by simp)).hasFDerivAt
  have hxs : ContDiffAt ℝ ∞ (fun y : V => (y,(0 : ℝ))) x :=
    contDiffAt_id.prodMk contDiffAt_const
  have hvsm : ContDiffAt ℝ ∞ v x :=
    (ev.contDiff.contDiffAt.comp x (hD.comp x hxs)).congr_of_eventuallyEq hv
  have hdv : HasFDerivAt v (ev.comp (M.comp L)) x :=
    (ev.hasFDerivAt.comp x (hd.comp x (ds 0))).congr_of_eventuallyEq hv
  have hda : HasDerivAt A (pre (M e)) 0 :=
    (pre.hasFDerivAt.comp_hasDerivAt 0 (hd.comp_hasDerivAt 0 (dt x))).congr_of_eventuallyEq ha
  have he : pre (M e) = fderiv ℝ v x := by
    rw [hdv.fderiv]
    apply ContinuousLinearMap.ext
    intro w
    exact (h.isSymmSndFDerivAt (by simp)) e (L w)
  rw [he] at hda
  exact ⟨hvsm,hda⟩

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [ChartedSpace E G] [LieGroup 𝓘(ℝ,E) ∞ G]

private theorem quotientDifferential :
    let c := unitChart E G
    let u := c (1 : G)
    let m := fun z : E × E => c (c.symm z.1 * (c.symm z.2)⁻¹)
    DifferentiableAt ℝ m (u,u) ∧ ∀ v w, fderiv ℝ m (u,u) (v,w) = v-w := by
  let c := unitChart E G
  let u := c (1 : G)
  let m (z : E × E) := c (c.symm z.1 * (c.symm z.2)⁻¹)
  have hc : (1 : G) ∈ c.source := mem_chart_source E _
  have hu : c.symm u = 1 := c.left_inv hc
  have hs := inverseChartSmooth (c.map_source hc)
  have hl : ContMDiffAt 𝓘(ℝ,E × E) 𝓘(ℝ,E) ∞ (fun z => c.symm z.1) (u,u) :=
    hs.comp (u,u) (contMDiffAt_iff_contDiffAt.mpr
      (ContinuousLinearMap.fst ℝ E E).contDiff.contDiffAt)
  have hr : ContMDiffAt 𝓘(ℝ,E × E) 𝓘(ℝ,E) ∞ (fun z => c.symm z.2) (u,u) :=
    hs.comp (u,u) (contMDiffAt_iff_contDiffAt.mpr
      (ContinuousLinearMap.snd ℝ E E).contDiff.contDiffAt)
  have hm : DifferentiableAt ℝ m (u,u) :=
    (chartAtOne (hl.mul hr.inv) (mul_inv_cancel _)).differentiableAt (by simp)
  let D := fderiv ℝ m (u,u)
  have hi : HasFDerivAt id (ContinuousLinearMap.id ℝ E) u := hasFDerivAt_id u
  have hconst : HasFDerivAt (fun _ : E => u) (0 : E →L[ℝ] E) u := hasFDerivAt_const _ _
  have h₁ : ∀ v, D (v,0) = v := by
    have he : (m ∘ (fun x : E => (x,u))) =ᶠ[𝓝 u] id := by
      filter_upwards [c.open_target.mem_nhds (c.map_source hc)] with x hx
      change c (c.symm x * (c.symm u)⁻¹) = x
      rw [hu,inv_one,mul_one,c.right_inv hx]
    have hpair : HasFDerivAt (fun x : E => (x,u))
        ((ContinuousLinearMap.id ℝ E).prod (0 : E →L[ℝ] E)) u := hi.prodMk hconst
    have hder := (hm.hasFDerivAt.comp (f := fun x : E => (x,u)) u hpair).unique
      (hi.congr_of_eventuallyEq he)
    exact fun v => congrArg (fun L : E →L[ℝ] E => L v) hder
  have h₂ : ∀ v, D (v,v) = 0 := by
    have he : (m ∘ (fun x : E => (x,x))) =ᶠ[𝓝 u] (fun _ => u) := by
      exact Eventually.of_forall fun x => by
        change c (c.symm x * (c.symm x)⁻¹) = c 1
        rw [mul_inv_cancel]
    have hpair : HasFDerivAt (fun x : E => (x,x))
        ((ContinuousLinearMap.id ℝ E).prod (ContinuousLinearMap.id ℝ E)) u := hi.prodMk hi
    have hder := (hm.hasFDerivAt.comp (f := fun x : E => (x,x)) u hpair).unique
      (hconst.congr_of_eventuallyEq he)
    exact fun v => congrArg (fun L : E →L[ℝ] E => L v) hder
  refine ⟨hm,?_⟩
  intro v w
  have e : (v,w) = (v-w,0) + (w,w) := (Prod.ext (sub_add_cancel v w) (zero_add w)).symm
  change D (v,w) = v-w
  rw [e,map_add,h₁,h₂,add_zero]

private theorem quotientVelocity {f g : ℝ → G}
    (hf : ContMDiffAt 𝓘(ℝ,ℝ) 𝓘(ℝ,E) ∞ f 0)
    (hg : ContMDiffAt 𝓘(ℝ,ℝ) 𝓘(ℝ,E) ∞ g 0) (hf₀ : f 0 = 1) (hg₀ : g 0 = 1) :
    let c := unitChart E G
    HasDerivAt (fun t => c (f t * (g t)⁻¹))
      (deriv (fun t => c (f t)) 0 - deriv (fun t => c (g t)) 0) 0 := by
  let c := unitChart E G
  let u := c (1 : G)
  let m (z : E × E) := c (c.symm z.1 * (c.symm z.2)⁻¹)
  let d (t : ℝ) := (c (f t),c (g t))
  have hd₀ : d 0 = (u,u) := by simp only [d,hf₀,hg₀,u]
  have hdf := ((chartAtOne hf hf₀).differentiableAt (by simp)).hasDerivAt
  have hdg := ((chartAtOne hg hg₀).differentiableAt (by simp)).hasDerivAt
  obtain ⟨hm,hval⟩ := quotientDifferential (E := E) (G := G)
  have hdm : HasFDerivAt m (fderiv ℝ m (u,u)) (d 0) := by rw [hd₀]; exact hm.hasFDerivAt
  have hd : HasDerivAt d (deriv (fun t => c (f t)) 0,deriv (fun t => c (g t)) 0) 0 :=
    hdf.prodMk hdg
  have h := hdm.comp_hasDerivAt 0 hd
  rw [hval] at h
  have hc : (1 : G) ∈ c.source := mem_chart_source E _
  have hf' : f 0 ∈ c.source := by rw [hf₀]; exact hc
  have hg' : g 0 ∈ c.source := by rw [hg₀]; exact hc
  apply h.congr_of_eventuallyEq
  filter_upwards [hf.continuousAt.preimage_mem_nhds (c.open_source.mem_nhds hf'),
    hg.continuousAt.preimage_mem_nhds (c.open_source.mem_nhds hg')] with t ht₁ ht₂
  change c (f t * (g t)⁻¹) = c (c.symm (c (f t)) * (c.symm (c (g t)))⁻¹)
  rw [c.left_inv ht₁,c.left_inv ht₂]

variable {X : Type*} [TopologicalSpace X] [ChartedSpace Plane X]
  {K : Subgroup G} {I : Set ℝ} {J : Type*} {P : ReductionAtlas E X K I J}

/-- Lie algebra coordinates at the identity of the gauge velocity in
an arbitrary frame of the fiber over x. -/
def velocity (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    {G : Type*} [Group G] [TopologicalSpace G] [ChartedSpace E G]
    (u : X → ℝ → G) (x : X) (a : G) : E :=
  deriv (fun t => unitChart E G (a⁻¹ * u x t * a)) 0

/-- An adjoint-bundle section is an equivariant Lie algebra valued
function on P₀, smooth in the reduction atlas. The differential of
conjugation here is the adjoint representation in the identity chart. -/
def AdjointSection (P : ReductionAtlas E X K I J) (ξ : X → G → E) : Prop :=
  (∀ x a g, ξ x (a*g) = fderiv ℝ (shift (unitChart E G) g⁻¹ g)
    (unitChart E G 1) (ξ x a)) ∧
  ∀ i x, x ∈ P.base i → 0 ∈ P.times i →
    ContDiffAt ℝ ∞ (fun z => ξ (back x z) (P.frame i (back x z) 0)) (origin x)

/-- The D₀-parallel frame through a at x. -/
def parallelFrame (D : FlatFamily P) (x : X) (a : G) (z : Plane) :=
  D.localT x (back x z) 0 * a

/-- Covariant differential of an adjoint section, evaluated in the
parallel frame through a and in the preferred chart at x. -/
def covariantDifferential (D : FlatFamily P) (ξ : X → G → E) (x : X) (a : G) :
    Plane →L[ℝ] E :=
  fderiv ℝ (fun z => ξ (back x z) (parallelFrame D x a z)) (origin x)

/-- Matrix of F_t-pulled-back short transport in the D₀-parallel frame. -/
def frameTransport (D : FlatFamily P) (F : X → ℝ → G) (x : X) (a : G)
    (p : Plane × ℝ) : G :=
  (parallelFrame D x a p.1)⁻¹ *
    pullTransport F p.2 x (back x p.1) (D.localT x (back x p.1) p.2) * a

/-- Connection one-form of F_t^*D_t. With right principal actions,
parallel transport has initial derivative minus the connection form. -/
def pulledConnection (D : FlatFamily P) (F : X → ℝ → G) (x : X) (a : G)
    (t : ℝ) : Plane →L[ℝ] E :=
  -fderiv ℝ (fun z => unitChart E G (frameTransport D F x a (z,t))) (origin x)

private theorem pointGauge {W : Set ℝ} {u : X → ℝ → G}
    (h₀ : 0 ∈ I) (hw : 0 ∈ W) (hu : SmoothBetween P W zeroTime zeroTime u)
    (x : X) (a : G) :
    ContMDiffAt 𝓘(ℝ,ℝ) 𝓘(ℝ,E) ∞ (fun t => a⁻¹ * u x t * a) 0 := by
  obtain ⟨i,hi,ht⟩ := P.cover x 0 h₀
  have hs := (hu x 0 hw i i hi ht hi ht).timeAt
  let b := (P.frame i x 0)⁻¹ * a
  have hb : ContMDiffAt 𝓘(ℝ,ℝ) 𝓘(ℝ,E) ∞ (fun _ : ℝ => b) 0 := contMDiffAt_const
  apply ((hb.inv.mul hs).mul hb).congr_of_eventuallyEq
  exact Eventually.of_forall fun t => by
    change a⁻¹ * u x t * a =
      b⁻¹ * ((P.frame i x 0)⁻¹ * u x t * P.frame i x 0) * b
    unfold b
    group

private theorem velocitySection {W : Set ℝ} {u : X → ℝ → G}
    (h₀ : 0 ∈ I) (hw : 0 ∈ W) (hu : SmoothBetween P W zeroTime zeroTime u)
    (hu₀ : ∀ x, u x 0 = 1) : AdjointSection P (velocity E u) := by
  let c := unitChart E G
  have hc : (1 : G) ∈ c.source := mem_chart_source E _
  constructor
  · intro x a g
    let f (t : ℝ) := a⁻¹ * u x t * a
    have hf := pointGauge h₀ hw hu x a
    have hf₀ : f 0 = 1 := by unfold f; rw [hu₀]; group
    have hread : ContDiffAt ℝ ∞ (fun t => c (f t)) 0 := chartAtOne hf hf₀
    have hm : g⁻¹ * c.symm (c 1) * g ∈ c.source := by
      rw [c.left_inv hc,mul_one,inv_mul_cancel]
      exact hc
    have hsh := shiftSmooth g⁻¹ g (c 1) (c.map_source hc) hm
    have hsh' : HasFDerivAt (shift c g⁻¹ g) (fderiv ℝ (shift c g⁻¹ g) (c 1)) (c (f 0)) := by
      rw [hf₀]
      exact (hsh.differentiableAt (by simp)).hasFDerivAt
    have hd := hsh'.comp_hasDerivAt 0 (hread.differentiableAt (by simp)).hasDerivAt
    have hfm : f 0 ∈ c.source := by rw [hf₀]; exact hc
    have he : (fun t => c ((a*g)⁻¹ * u x t * (a*g))) =ᶠ[𝓝 (0 : ℝ)]
        shift c g⁻¹ g ∘ (fun t => c (f t)) := by
      filter_upwards [hf.continuousAt.preimage_mem_nhds (c.open_source.mem_nhds hfm)] with t ht
      change c ((a*g)⁻¹ * u x t * (a*g)) = c (g⁻¹ * c.symm (c (f t)) * g)
      rw [c.left_inv ht]
      apply congrArg (fun w : G => c w)
      change (a*g)⁻¹ * u x t * (a*g) = g⁻¹ * (a⁻¹ * u x t * a) * g
      group
    exact (hd.congr_of_eventuallyEq he).deriv
  · intro i x hi ht
    let A (p : Plane × ℝ) := (P.frame i (back x p.1) 0)⁻¹ *
      u (back x p.1) p.2 * P.frame i (back x p.1) 0
    have hA : ContMDiffAt 𝓘(ℝ,Plane × ℝ) 𝓘(ℝ,E) ∞ A (origin x,0) :=
      hu x 0 hw i i hi ht hi ht x (origin x) (origin_mem x) (back_origin x)
    have hA₀ : A (origin x,0) = 1 := by
      unfold A
      simp only [hu₀,mul_one,inv_mul_cancel]
    exact (mixedDerivative (fun p => c (A p)) (origin x) (chartAtOne hA hA₀)).1

private theorem parallelGaugeRegular (D : FlatFamily P) {W : Set ℝ} {u : X → ℝ → G}
    (h₀ : 0 ∈ I) (hw : 0 ∈ W) (hu : SmoothBetween P W zeroTime zeroTime u)
    (x : X) (a : G) :
    ContMDiffAt 𝓘(ℝ,Plane × ℝ) 𝓘(ℝ,E) ∞
      (fun p => (parallelFrame D x a p.1)⁻¹ * u (back x p.1) p.2 * parallelFrame D x a p.1)
      (origin x,0) := by
  obtain ⟨i,hi,ht⟩ := P.cover x 0 h₀
  let B := (P.frame i x 0)⁻¹ * a
  let S (y : X) (_ : ℝ) := (P.frame i y 0)⁻¹ * (D.localT x y 0 * a)
  have hloc := (D.localSmooth i x x 0 hi hi (mem_of_mem_nhds (D.patch_mem x)) ht).reparam
    (zeroTimeReg x 0)
  have hc : GReg E (fun _ : X => fun _ : ℝ => B) x 0 := GReg.const B
  have hs : GReg E S x 0 := by
    apply (hloc.mul hc).congr
    exact Eventually.of_forall fun _ => by unfold S B zeroTime; group
  have hmid := hu x 0 hw i i hi ht hi ht
  have hh : GReg E (fun y t => (D.localT x y 0 * a)⁻¹ * u y t * (D.localT x y 0 * a)) x 0 := by
    apply ((hs.inv.mul hmid).mul hs).congr
    exact Eventually.of_forall fun _ => by unfold S zeroTime; group
  exact hh x (origin x) (origin_mem x) (back_origin x)

private theorem transportRelative (D : FlatFamily P) {W : Set ℝ} {F u : X → ℝ → G}
    (h₀ : 0 ∈ I) (hw : W ∈ 𝓝 (0 : ℝ)) (hi : W ⊆ I)
    (he : GaugeIdentity D W F u) (x : X) (a : G) :
    let w := fun p : Plane × ℝ => (parallelFrame D x a p.1)⁻¹ *
      u (back x p.1) p.2 * parallelFrame D x a p.1
    ∀ᶠ p in 𝓝 (origin x,(0 : ℝ)), frameTransport D F x a p =
      w p * (w (origin x,p.2))⁻¹ := by
  let z := origin x
  have hb : ContinuousAt (fun p : Plane × ℝ => back x p.1) (z,0) := by
    have hf : ContinuousAt (fun p : Plane × ℝ => p.1) (z,0) := continuousAt_fst
    exact ((chartAt Plane x).symm.continuousAt (origin_mem x)).tendsto.comp hf.tendsto
  have hm : D.patch x ∈ 𝓝 (back x z) := by rw [back_origin]; exact D.patch_mem x
  have ht : ContinuousAt (fun p : Plane × ℝ => p.2) (z,0) := continuousAt_snd
  have hframe : parallelFrame D x a (origin x) = a := by
    unfold parallelFrame
    rw [back_origin,localT_identity D x h₀,one_mul]
  filter_upwards [hb.preimage_mem_nhds hm,ht.preimage_mem_nhds hw] with p hp hpt
  let y := back x p.1
  obtain ⟨q,hq⟩ := D.paths x y hp
  have h := he p.2 hpt q
  rw [D.short x y hp q hq p.2 (hi hpt),D.short x y hp q hq 0 h₀] at h
  change (u y p.2)⁻¹ * pullTransport F p.2 x y (D.localT x y p.2) * u x p.2 =
    D.localT x y 0 at h
  have heq : pullTransport F p.2 x y (D.localT x y p.2) =
      u y p.2 * D.localT x y 0 * (u x p.2)⁻¹ := by
    rw [← h]
    group
  change (parallelFrame D x a p.1)⁻¹ * pullTransport F p.2 x y (D.localT x y p.2) * a =
    ((parallelFrame D x a p.1)⁻¹ * u y p.2 * parallelFrame D x a p.1) *
    ((parallelFrame D x a (origin x))⁻¹ * u (back x (origin x)) p.2 *
       parallelFrame D x a (origin x))⁻¹
  rw [heq,hframe,back_origin]
  change (D.localT x y 0 * a)⁻¹ * (u y p.2 * D.localT x y 0 * (u x p.2)⁻¹) * a =
    ((D.localT x y 0 * a)⁻¹ * u y p.2 * (D.localT x y 0 * a)) * (a⁻¹ * u x p.2 * a)⁻¹
  group

/-- Differentiation of the transport identity. The conclusion is an equality
of derivatives of continuous linear maps on the whole surface model space. -/
theorem gaugeDifferential (D : FlatFamily P) {W : Set ℝ} {F u : X → ℝ → G}
    (h₀ : 0 ∈ I) (hw : W ∈ 𝓝 (0 : ℝ)) (hi : W ⊆ I)
    (hu : SmoothBetween P W zeroTime zeroTime u) (hu₀ : ∀ x, u x 0 = 1)
    (he : GaugeIdentity D W F u) :
    AdjointSection P (velocity E u) ∧
    (∀ x a, HasDerivAt (fun t => unitChart E G (a⁻¹ * u x t * a)) (velocity E u x a) 0) ∧
    ∀ x a, HasDerivAt (pulledConnection D F x a)
      (-(covariantDifferential D (velocity E u) x a)) 0 := by
  have hw₀ := mem_of_mem_nhds hw
  refine ⟨velocitySection h₀ hw₀ hu hu₀,?_,?_⟩
  · intro x a
    have h := pointGauge h₀ hw₀ hu x a
    have h' : a⁻¹ * u x 0 * a = 1 := by rw [hu₀]; group
    exact ((chartAtOne h h').differentiableAt (by simp)).hasDerivAt
  · intro x a
    let z := origin x
    let c := unitChart E G
    let w (p : Plane × ℝ) := (parallelFrame D x a p.1)⁻¹ *
      u (back x p.1) p.2 * parallelFrame D x a p.1
    let T (p : Plane × ℝ) := c (frameTransport D F x a p)
    let v (y : Plane) := deriv (fun t => T (y,t)) 0
    let ξ (y : Plane) := velocity E u (back x y) (parallelFrame D x a y)
    have hws : ContMDiffAt 𝓘(ℝ,Plane × ℝ) 𝓘(ℝ,E) ∞ w (z,0) :=
      parallelGaugeRegular D h₀ hw₀ hu x a
    have hw₁ (y : Plane) : w (y,0) = 1 := by
      change (parallelFrame D x a y)⁻¹ * u (back x y) 0 * parallelFrame D x a y = 1
      rw [hu₀]
      group
    have hfix : ContDiffAt ℝ ∞ (fun p : Plane × ℝ => (z,p.2)) (z,0) :=
      contDiffAt_const.prodMk (ContinuousLinearMap.snd ℝ Plane ℝ).contDiff.contDiffAt
    have hwr : ContMDiffAt 𝓘(ℝ,Plane × ℝ) 𝓘(ℝ,E) ∞ (fun p => w (z,p.2)) (z,0) :=
      hws.comp (z,0) (contMDiffAt_iff_contDiffAt.mpr hfix)
    have hrel : ∀ᶠ p in 𝓝 (z,(0 : ℝ)), frameTransport D F x a p = w p * (w (z,p.2))⁻¹ :=
      transportRelative D h₀ hw hi he x a
    have hT : ContDiffAt ℝ ∞ T (z,0) := by
      have he₁ : w (z,0) * (w (z,0))⁻¹ = 1 := mul_inv_cancel _
      apply (chartAtOne (hws.mul hwr.inv) he₁).congr_of_eventuallyEq
      exact hrel.mono fun _ hp => congrArg c hp
    have hmix := mixedDerivative T z hT
    have hpoint (y : Plane) : ContMDiffAt 𝓘(ℝ,ℝ) 𝓘(ℝ,E) ∞ (fun t => w (y,t)) 0 :=
      pointGauge h₀ hw₀ hu (back x y) (parallelFrame D x a y)
    have hv : ∀ᶠ y in 𝓝 z, v y = ξ y - ξ z := by
      filter_upwards [rectangleEventually hrel] with y hy
      have hd := quotientVelocity (hpoint y) (hpoint z) (hw₁ y) (hw₁ z)
      have heq : (fun t => T (y,t)) =ᶠ[𝓝 (0 : ℝ)]
          (fun t => c (w (y,t) * (w (z,t))⁻¹)) :=
        hy.mono fun _ h => congrArg c h
      exact (hd.congr_of_eventuallyEq heq).deriv
    have hdξ : HasFDerivAt ξ (fderiv ℝ v z) z := by
      have hdv : HasFDerivAt v (fderiv ℝ v z) z :=
        (hmix.1.differentiableAt (by simp)).hasFDerivAt
      apply (hdv.add_const (ξ z)).congr_of_eventuallyEq
      filter_upwards [hv] with y hy
      change ξ y = v y + ξ z
      rw [hy,sub_add_cancel]
    change HasDerivAt (fun t => -(fderiv ℝ (fun y => T (y,t)) z)) (-(fderiv ℝ ξ z)) 0
    rw [hdξ.fderiv]
    exact hmix.2.neg

end ComplexFiberBundle.Geometry.Energy.GaugeVariation
end
