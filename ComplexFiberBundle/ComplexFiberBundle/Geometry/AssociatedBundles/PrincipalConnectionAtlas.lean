import ComplexFiberBundle.Geometry.AssociatedBundles.SmoothHomJetCalculus

noncomputable section
open Filter Set
open scoped Topology Manifold ContDiff
open NzLean.HolomorphicConnections.ReductionCharts
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6
set_option maxHeartbeats 2700000
namespace NzLean.ComplexGeometry.SmoothEffectiveConnectionLifting
universe u v

section BaseForms

variable {S : Type u} [TopologicalSpace S] {ι : Type v}

/-- Local holomorphic parameters with the underlying smooth structure.
In particular the inverse manifold charts are such parameters. -/
structure Test {E : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedSpace ℝ E] [ChartedSpace E S] (b : E → S) (x : E) : Prop where
  realSmooth : ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ b x
  hol : ∀ᶠ y in 𝓝 x, HolAt E b y

def velocity {E : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [ChartedSpace E S] (b : E → S) (x v : E) : E :=
  fderiv ℂ ((chartAt E (b x)) ∘ b) x v

/-- Smooth (1,0)-forms on the opens of the cover. Smoothness is tested
on pullbacks to local holomorphic parameters, on each fixed vector.
The linear maps are complex-linear. Values outside an open are set to zero
to give a unique total representative of a local form. -/
structure Forms (U : Domains S ι) (E V : Type u)
    [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E]
    [ChartedSpace E S] [NormedAddCommGroup V] [NormedSpace ℂ V]
    [NormedSpace ℝ V] where
  coeff : ι → S → E →ₗ[ℂ] V
  off : ∀ i s, s ∉ U.dom i → coeff i s = 0
  smooth : ∀ i (b : E → S) x, Test b x → b x ∈ U.dom i → ∀ v : E,
    ContDiffAt ℝ ∞ (fun y => coeff i (b y) (velocity b y v)) x

variable {E V W : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedSpace ℝ E] [ChartedSpace E S]
  [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℂ W] [NormedSpace ℝ W]
  {U : Domains S ι}

namespace Forms

theorem ext_on {a b : Forms U E V}
    (h : ∀ i s, s ∈ U.dom i → ∀ v, a.coeff i s v = b.coeff i s v) : a = b := by
  have e : a.coeff = b.coeff := by
    funext i s
    by_cases hs : s ∈ U.dom i
    · exact LinearMap.ext (h i s hs)
    · rw [a.off i s hs, b.off i s hs]
  cases a with
  | mk a ha sa =>
    cases b with
    | mk b hb sb =>
      change a = b at e
      cases e
      rfl

def plus (a b : Forms U E V) : Forms U E V where
  coeff i s := a.coeff i s + b.coeff i s
  off i s h := by rw [a.off i s h, b.off i s h, add_zero]
  smooth i p x hp hi v := (a.smooth i p x hp hi v).add (b.smooth i p x hp hi v)

def minus (a b : Forms U E V) : Forms U E V where
  coeff i s := a.coeff i s - b.coeff i s
  off i s h := by rw [a.off i s h, b.off i s h, sub_zero]
  smooth i p x hp hi v := (a.smooth i p x hp hi v).sub (b.smooth i p x hp hi v)

variable [IsScalarTower ℝ ℂ V] [IsScalarTower ℝ ℂ W]

def post (a : Forms U E V) (L : V →L[ℂ] W) : Forms U E W where
  coeff i s := L.toLinearMap.comp (a.coeff i s)
  off := by
    intro i s h
    apply LinearMap.ext
    intro v
    change L (a.coeff i s v) = 0
    rw [a.off i s h]
    exact map_zero L
  smooth := by
    intro i p x hp hi v
    exact (L.restrictScalars ℝ).contDiff.contDiffAt.comp x (a.smooth i p x hp hi v)

def mix (a b : Forms U E V) (t : ℂ) : Forms U E V :=
  a.plus ((b.minus a).post (t • ContinuousLinearMap.id ℂ V))

end Forms

end BaseForms

section PrincipalAtlas

variable {S : Type u} [TopologicalSpace S] {ι : Type v} {U : Domains S ι}

def gauge {G X : Type u} [Group G] [TopologicalSpace G] [TopologicalSpace X]
    (D : ProductAtlas U G X) (i j : ι) (s : S) : G :=
  D.fiber i (D.frame j s 1)

/-- A holomorphic principal bundle presented by equivariant product
trivializations. The transition functions are read from the actual frames. -/
structure Principal (U : Domains S ι) (E V G X : Type u)
    [NormedAddCommGroup E] [NormedSpace ℂ E] [ChartedSpace E S]
    [NormedAddCommGroup V] [NormedSpace ℂ V]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [ChartedSpace V G]
    [TopologicalSpace X] where
  lie : LieCharts V G
  atlas : ProductAtlas U G X
  right : ∀ i j s, s ∈ U.dom i → s ∈ U.dom j → ∀ a : G,
    atlas.fiber i (atlas.frame j s a) = gauge atlas i j s * a
  hol : ∀ i j s, s ∈ U.dom i → s ∈ U.dom j →
    HolAt V (gauge atlas i j ∘ (chartAt E s).symm) (chartAt E s s)

variable {E V G X : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [ChartedSpace E S] [NormedAddCommGroup V] [NormedSpace ℂ V]
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [ChartedSpace V G]
  [TopologicalSpace X]

namespace Principal

variable (P : Principal U E V G X)

theorem frame_eq (i j : ι) (s : S) (hi : s ∈ U.dom i) (hj : s ∈ U.dom j) :
    P.atlas.frame i s (gauge P.atlas i j s) = P.atlas.frame j s 1 := by
  have hp := P.atlas.proj_frame j s hj (1 : G)
  have h := P.atlas.frame_fiber i (P.atlas.frame j s 1) (by rwa [hp])
  rw [hp] at h
  exact h

theorem cocycle (i j k : ι) (s : S) (hi : s ∈ U.dom i)
    (hj : s ∈ U.dom j) (hk : s ∈ U.dom k) :
    gauge P.atlas i k s = gauge P.atlas i j s * gauge P.atlas j k s :=
  (congrArg (P.atlas.fiber i) (P.frame_eq j k s hj hk)).symm.trans
    (P.right i j s hi hj (gauge P.atlas j k s))

def turn (i j : ι) (s : S) : E × V →L[ℂ] V :=
  jet V (gauge P.atlas i j ∘ (chartAt E s).symm) (chartAt E s s)

theorem turn_comp (i j k : ι) (s : S) (hi : s ∈ U.dom i)
    (hj : s ∈ U.dom j) (hk : s ∈ U.dom k) (v : E) (a : V) :
    P.turn i k s (v,a) = P.turn j k s (v,P.turn i j s (v,a)) := by
  unfold turn
  refine jet_mul P.lie (P.hol i j s hi hj) (P.hol j k s hj hk) ?_ v a
  filter_upwards [backInOpen (V := E) s (U.opens i) hi,
    backInOpen (V := E) s (U.opens j) hj, backInOpen (V := E) s (U.opens k) hk]
    with y hy hy' hy''
  exact P.cocycle i j k _ hy hy' hy''

theorem turn_vertical (i j : ι) (s : S) (hi : s ∈ U.dom i)
    (hj : s ∈ U.dom j) (a : V) :
    P.turn i j s (0,a) = adj V (gauge P.atlas i j s) a := by
  unfold turn
  rw [jet_vertical P.lie (P.hol i j s hi hj)]
  simp only [Function.comp_apply, (chartAt E s).left_inv (mem_chart_source E s)]

theorem turn_formula (i j : ι) (s : S) (hi : s ∈ U.dom i)
    (hj : s ∈ U.dom j) (v : E) (a : V) :
    P.turn i j s (v,a) = adj V (gauge P.atlas i j s) a +
      logarithmic V (gauge P.atlas i j ∘ (chartAt E s).symm) (chartAt E s s) v := by
  unfold turn
  rw [jet_formula P.lie (P.hol i j s hi hj)]
  simp only [Function.comp_apply, (chartAt E s).left_inv (mem_chart_source E s)]

variable [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E]
  [NormedSpace ℝ V] [IsScalarTower ℝ ℂ V]

/-- Changing a local connection form preserves real smoothness. -/
theorem turn_smooth (i j : ι) {b : E → S} {x : E} (hb : Test b x)
    (hi : b x ∈ U.dom i) (hj : b x ∈ U.dom j) (v : E) {a : E → V}
    (ha : ContDiffAt ℝ ∞ a x) :
    ContDiffAt ℝ ∞ (fun y => P.turn i j (b y) (velocity b y v,a y)) x := by
  let g := gauge P.atlas i j
  have h₁ : ∀ᶠ y in 𝓝 x, b y ∈ U.dom i :=
    hb.realSmooth.continuousAt ((U.opens i).mem_nhds hi)
  have h₂ : ∀ᶠ y in 𝓝 x, b y ∈ U.dom j :=
    hb.realSmooth.continuousAt ((U.opens j).mem_nhds hj)
  have he (y : E) (hy : HolAt E b y) :
      g ∘ b =ᶠ[𝓝 y] (g ∘ (chartAt E (b y)).symm) ∘ ((chartAt E (b y)) ∘ b) := by
    filter_upwards [staysInChart (V := E) hy.1] with z hz
    simp only [Function.comp_apply, (chartAt E (b y)).left_inv hz]
  have hg : ∀ᶠ y in 𝓝 x, HolAt V (g ∘ b) y := by
    filter_upwards [hb.hol, h₁, h₂] with y hy hy₁ hy₂
    exact holCongr (preHol (f := g ∘ (chartAt E (b y)).symm) hy.2
      (P.hol i j (b y) hy₁ hy₂)) (he y hy)
  apply (smoothJet P.lie hg v ha).congr_of_eventuallyEq
  filter_upwards [hb.hol, h₁, h₂] with y hy hy₁ hy₂
  exact (jet_reparam P.lie (t := (chartAt E (b y)) ∘ b)
    (hy.2.differentiableAt (by simp)) (P.hol i j (b y) hy₁ hy₂)
    (he y hy) v (a y)).symm

end Principal

end PrincipalAtlas

section LinearIdentities

variable {E V : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup V] [NormedSpace ℂ V]

theorem linear_mix (d : (E × V) →L[ℂ] V) (v : E) (a b : V) (t : ℂ) :
    d (v,a + t • (b - a)) = d (v,a) + t • (d (v,b) - d (v,a)) := by
  rw [← map_sub, ← map_smul, ← map_add]
  apply congrArg (fun z : E × V => d z)
  apply Prod.ext
  · change v = v + t • (v - v)
    rw [sub_self, smul_zero, add_zero]
  · rfl

theorem linear_average {ι : Type v} (d : (E × V) →L[ℂ] V) (v : E)
    (s : Finset ι) (w : ι → ℂ) (hw : ∑ i ∈ s, w i = 1) (a : ι → V) :
    d (v,∑ i ∈ s, w i • a i) = ∑ i ∈ s, w i • d (v,a i) := by
  have e : (v,∑ i ∈ s, w i • a i) = ∑ i ∈ s, w i • (v,a i) := by
    apply Prod.ext
    · change v = (ContinuousLinearMap.fst ℂ E V) (∑ i ∈ s, w i • (v,a i))
      rw [map_sum]
      simp only [map_smul]
      change v = ∑ i ∈ s, w i • v
      rw [← Finset.sum_smul, hw, one_smul]
    · change (∑ i ∈ s, w i • a i) =
        (ContinuousLinearMap.snd ℂ E V) (∑ i ∈ s, w i • (v,a i))
      rw [map_sum]
      simp only [map_smul]
      rfl
  rw [e, map_sum]
  simp only [map_smul]

theorem weighted_mix {ι : Type v} (s : Finset ι) (w : ι → ℂ) (t : ℂ)
    (a b c : ι → V) (h : ∀ i, c i = a i + t • (b i - a i)) :
    (∑ i ∈ s, w i • c i) = (∑ i ∈ s, w i • a i) +
      t • ((∑ i ∈ s, w i • b i) - ∑ i ∈ s, w i • a i) := by
  rw [← Finset.sum_sub_distrib, Finset.smul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  rw [h i, smul_add, smul_comm (w i) t, smul_sub]

end LinearIdentities

section Connections

variable {S E V G X : Type u} {ι : Type v} [TopologicalSpace S]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E]
  [ChartedSpace E S] [NormedAddCommGroup V] [NormedSpace ℂ V]
  [NormedSpace ℝ V] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [ChartedSpace V G] [TopologicalSpace X] {U : Domains S ι}

/-- Principal complex connections in local-section coordinates. The
compatibility equation is the full gauge law proved in turn_formula. -/
structure Connection (P : Principal U E V G X) where
  a : Forms U E V
  compatible : ∀ i j s, s ∈ U.dom i → s ∈ U.dom j → ∀ v : E,
    a.coeff j s v = P.turn i j s (v,a.coeff i s v)

namespace Connection

variable {P : Principal U E V G X}

theorem ext_on {A B : Connection P}
    (h : ∀ i s, s ∈ U.dom i → ∀ v, A.a.coeff i s v = B.a.coeff i s v) : A = B := by
  have e : A.a = B.a := Forms.ext_on h
  cases A with
  | mk a ha =>
    cases B with
    | mk b hb =>
      change a = b at e
      cases e
      rfl

/-- The form on the total space in left-trivialized group velocities. -/
def read (A : Connection P) (i : ι) (s : S) (g : G) (v : E) (ξ : V) : V :=
  adj V g (A.a.coeff i s v) + ξ

theorem normalized (A : Connection P) (i : ι) (s : S) (g : G) (ξ : V) :
    A.read i s g 0 ξ = ξ := by simp [read]

theorem equivariant (A : Connection P) (i : ι) (s : S) (g h : G) (v : E) (ξ : V) :
    A.read i s (g * h) v (adj V h ξ) = adj V h (A.read i s g v ξ) := by
  unfold read
  rw [adj_mul P.lie, map_add]

theorem change_frame (A : Connection P) (i j : ι) (s : S)
    (hi : s ∈ U.dom i) (hj : s ∈ U.dom j) (h : G) (v : E) (ξ : V) :
    A.read i s (gauge P.atlas i j s * h) v
      (adj V h (logarithmic V (gauge P.atlas i j ∘ (chartAt E s).symm)
        (chartAt E s s) v) + ξ) = A.read j s h v ξ := by
  unfold read
  rw [adj_mul P.lie, A.compatible i j s hi hj v,
    P.turn_formula i j s hi hj, map_add, add_assoc]

variable [IsScalarTower ℝ ℂ V]

def mix (A B : Connection P) (t : ℂ) : Connection P where
  a := A.a.mix B.a t
  compatible := by
    intro i j s hi hj v
    change A.a.coeff j s v + t • (B.a.coeff j s v - A.a.coeff j s v) =
      P.turn i j s (v,A.a.coeff i s v + t • (B.a.coeff i s v - A.a.coeff i s v))
    rw [A.compatible i j s hi hj v, B.compatible i j s hi hj v, linear_mix]

theorem mix_value (A B : Connection P) (t : ℂ) (i : ι) (s : S) (v : E) :
    (A.mix B t).a.coeff i s v =
      A.a.coeff i s v + t • (B.a.coeff i s v - A.a.coeff i s v) := rfl

variable [IsScalarTower ℝ ℂ E]

theorem read_smooth (A : Connection P) (i : ι) {p : E → S} {x : E}
    (hp : Test p x) (hi : p x ∈ U.dom i) {g : E → G}
    (hg : ∀ᶠ y in 𝓝 x, HolAt V g y) (v : E) {ξ : E → V}
    (hξ : ContDiffAt ℝ ∞ ξ x) : ContDiffAt ℝ ∞
      (fun y => A.read i (p y) (g y) (velocity p y v) (ξ y)) x := by
  have d := (smoothJet P.lie hg (0 : E) (A.a.smooth i p x hp hi v)).add hξ
  apply d.congr_of_eventuallyEq
  filter_upwards [hg] with y hy
  rw [jet_vertical P.lie hy]
  rfl

end Connection

end Connections

end NzLean.ComplexGeometry.SmoothEffectiveConnectionLifting
end
