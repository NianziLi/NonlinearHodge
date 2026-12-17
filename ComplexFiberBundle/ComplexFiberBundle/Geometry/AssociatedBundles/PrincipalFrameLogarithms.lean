import ComplexFiberBundle.Geometry.AssociatedBundles.RelativeHolomorphicityOfAssociatedLifts
import ComplexFiberBundle.Geometry.AssociatedBundles.AssociatedLiftChartChange
import ComplexFiberBundle.Geometry.PrincipalBundles.PrincipalHorizontalProducts
import ComplexFiberBundle.Analysis.ComplexAnalysis.MultiComplexJacobian
import ComplexFiberBundle.Geometry.HolomorphicConnections.PureConnectionExistence
import ComplexFiberBundle.Geometry.WeilCriterion.Representations.WeilFieldEvaluation
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Group
import Mathlib.Tactic.Ring

noncomputable section

open Filter
open scoped Manifold Topology ContDiff
open NonlinearHodge NonlinearHodge.PaperGeometry
open NonlinearHodge.PaperGeometry.AssociatedHiggs
open NonlinearHodge.PaperGeometry.FlatCharts
open NonlinearHodge.PaperGeometry.FlatCharts.PrincipalGeometry
open NzLean.ComplexGeometry.AssociatedBundle (HolomorphicAction coeff01)
open NzLean.HolomorphicConnections.AssociatedLiftChartChange (td td_comp td_pair)

set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6
set_option maxHeartbeats 2700000

namespace NzLean.ComplexGeometry.Theorem237

/- Source — arXiv:2602.13838v3, §2, Associated bundles, Theorem 2.37,
   Lemmas 2.30 and 2.32, and Atiyah (1957), Proposition 4.

   The parent is Theorem 2.37. We use the project's holomorphic principal
   trivializations and the differentials of conjugation and of the action.
   The Atiyah cocycle is the difference of the local flat splittings.
   The degree-one Čech–Dolbeault comparison uses smooth local primitives
   and a single global smooth primitive for a boundary. We construct its
   forward map on every Čech class and its equivalence with the classes
   represented by sections of the image sheaf of ∂̄. The general local
   Dolbeault lemma for unrelated closed forms remains separate from this
   calculation. All representatives occurring here have explicit primitives. -/

universe u

variable {R S G Y : ComplexManifold.{u}}

abbrev modelI (M : ComplexManifold.{u}) := 𝓘(ℂ,M.model)

abbrev Plot (M : ComplexManifold.{u}) (p : M.model → M.carrier)
    (x : M.model) : Prop :=
  ∀ᶠ z in 𝓝 x, MDifferentiableAt 𝓘(ℂ,M.model) (modelI M) p z

theorem near_near {X : Type*} [TopologicalSpace X] {x : X} {p : X → Prop}
    (h : ∀ᶠ z in 𝓝 x, p z) : ∀ᶠ y in 𝓝 x, ∀ᶠ z in 𝓝 y, p z := by
  obtain ⟨U,hU,hu,hx⟩ := mem_nhds_iff.mp (show {z | p z} ∈ 𝓝 x from h)
  filter_upwards [hu.mem_nhds hx] with y hy
  exact Filter.mem_of_superset (hu.mem_nhds hy) hU

theorem fst_near {X Z : Type*} [TopologicalSpace X] [TopologicalSpace Z]
    {x : X} {p : X → Prop} (h : ∀ᶠ t in 𝓝 x, p t) (z : Z) :
    ∀ᶠ t in 𝓝 (x,z), p t.1 := by
  have c : ContinuousAt (@Prod.fst X Z) (x,z) := continuous_fst.continuousAt
  exact c.tendsto.eventually h

theorem snd_near {X Z : Type*} [TopologicalSpace X] [TopologicalSpace Z]
    {z : Z} {p : Z → Prop} (h : ∀ᶠ t in 𝓝 z, p t) (x : X) :
    ∀ᶠ t in 𝓝 (x,z), p t.2 := by
  have c : ContinuousAt (@Prod.snd X Z) (x,z) := continuous_snd.continuousAt
  exact c.tendsto.eventually h

theorem differential_id (M : ComplexManifold.{u}) (x : M.carrier) (v : M.model) :
    td (modelI M) (modelI M) id x v = v := by
  unfold td
  rw [mfderiv_id] <;> rfl

theorem differential_const (M N : ComplexManifold.{u}) (x : M.carrier)
    (y : N.carrier) (v : M.model) :
    td (modelI M) (modelI N) (fun _ => y) x v = 0 := by
  unfold td
  rw [mfderiv_const] <;> rfl

theorem differential_germ {M N : ComplexManifold.{u}}
    {f g : M.carrier → N.carrier} {x : M.carrier}
    (h : f =ᶠ[𝓝 x] g) (v : M.model) :
    td (modelI M) (modelI N) f x v = td (modelI M) (modelI N) g x v := by
  exact congrArg (fun L : M.model →L[ℂ] N.model => L v)
    (h.mfderiv_eq (I := modelI M) (I' := modelI N))

theorem chart_cancel (M : ComplexManifold.{u}) (x : M.carrier) (v : M.model) :
    td 𝓘(ℂ,M.model) (modelI M) (decode M x) 0
      (td (modelI M) 𝓘(ℂ,M.model) (encode M x) x v) = v := by
  let e := chartAt M.model x
  have hz : encode M x x = 0 := by
    change e x - e x = 0
    exact sub_self _
  have he : MDifferentiableAt (modelI M) 𝓘(ℂ,M.model) (encode M x) x :=
    encode_hol M (mem_chart_source M.model x)
  have hd : MDifferentiableAt 𝓘(ℂ,M.model) (modelI M) (decode M x)
      (encode M x x) := by
    rw [hz]
    exact decode_hol M (zero_mem_centeredTarget M x)
  have h : decode M x ∘ encode M x =ᶠ[𝓝 x] id := by
    filter_upwards [e.open_source.mem_nhds (mem_chart_source M.model x)] with y hy
    exact decode_encode M hy
  have h' := differential_germ (M := M) (N := M) h v
  rw [td_comp he hd,hz,differential_id M x v] at h'
  exact h'

/-- The real structures used in the several-variable Jacobian theorem
    are restrictions of the complex structures. -/
theorem jacobian_hol {E F : Type u}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    {f : E → F} {x : E} (hf : ∀ᶠ z in 𝓝 x, DifferentiableAt ℂ f z) :
    DifferentiableAt ℂ (fderiv ℂ f) x := by
  letI : NormedSpace ℝ E := NormedSpace.restrictScalars ℝ ℂ E
  letI : NormedSpace ℝ F := NormedSpace.restrictScalars ℝ ℂ F
  letI : IsScalarTower ℝ ℂ E := by
    constructor
    intro a b v
    rw [Algebra.smul_def a b]
    exact mul_smul (algebraMap ℝ ℂ a) b v
  letI : IsScalarTower ℝ ℂ F := by
    constructor
    intro a b v
    rw [Algebra.smul_def a b]
    exact mul_smul (algebraMap ℝ ℂ a) b v
  letI : CompleteSpace F := FiniteDimensional.complete ℂ F
  exact MultiComplexRegularity.differentiableAt_jacobian hf

theorem partial_holomorphic {E F H : Type u}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    [NormedAddCommGroup H] [NormedSpace ℂ H] [FiniteDimensional ℂ H]
    (f : E × F → H) (a : F → E) (x : F) (v : E)
    (ha : DifferentiableAt ℂ a x)
    (hf : ∀ᶠ z in 𝓝 (a x,x), DifferentiableAt ℂ f z) :
    DifferentiableAt ℂ
      (fun z => td 𝓘(ℂ,E) 𝓘(ℂ,H) (fun t => f (t,z)) (a z) v) x := by
  let graph : F → E × F := fun z => (a z,z)
  have hp : DifferentiableAt ℂ graph x := ha.prodMk differentiableAt_id
  have hj : DifferentiableAt ℂ (fderiv ℂ f) (graph x) := jacobian_hol hf
  have hjg : DifferentiableAt ℂ (fderiv ℂ f ∘ graph) x := hj.comp x hp
  have hc : DifferentiableAt ℂ (fun _ : F => (v,(0 : F))) x := by
    apply differentiableAt_const
  have h : DifferentiableAt ℂ (fun z => fderiv ℂ f (a z,z) (v,0)) x :=
    hjg.clm_apply hc
  apply h.congr_of_eventuallyEq
  filter_upwards [hp.continuousAt.tendsto.eventually hf] with z hz
  have hi : HasFDerivAt (fun t : E => t) (ContinuousLinearMap.id ℂ E) (a z) :=
    (ContinuousLinearMap.id ℂ E).hasFDerivAt
  have hk : HasFDerivAt (fun _ : E => z) (0 : E →L[ℂ] F) (a z) := by
    apply hasFDerivAt_const
  let line : E → E × F := fun t => (t,z)
  have df : DifferentiableAt ℂ f (line (a z)) := hz
  have d := (df.hasFDerivAt.comp (a z) (hi.prodMk hk)).fderiv
  have hmf := mfderiv_eq_fderiv (𝕜 := ℂ)
    (f := fun t : E => f (t,z)) (x := a z)
  have ev := congrArg (fun L : E →L[ℂ] H => L v) hmf
  have hm : td 𝓘(ℂ,E) 𝓘(ℂ,H) (fun t => f (t,z)) (a z) v =
      fderiv ℂ (fun t => f (t,z)) (a z) v := ev
  change td 𝓘(ℂ,E) 𝓘(ℂ,H) (fun t => f (t,z)) (a z) v =
    fderiv ℂ f (a z,z) (v,0)
  exact hm.trans (congrArg (fun L : E →L[ℂ] H => L v) d)

structure PointCover (S : ComplexManifold.{u}) where
  U : S.carrier → Set S.carrier
  op : ∀ i : S.carrier, IsOpen (U i)
  center : ∀ i : S.carrier, i ∈ U i

def commonCover (U V : PointCover S) : PointCover S where
  U i := U.U i ∩ V.U i
  op i := (U.op i).inter (V.op i)
  center i := ⟨U.center i,V.center i⟩

variable [Group G.carrier]

section PrincipalFrames

variable (P : PrincipalGeometry R S G)

def baseCover : PointCover S where
  U i := (P.chart i).baseSet
  op i := (P.chart i).open_baseSet
  center i := P.covers i

def frameAt (i s : S.carrier) : R.carrier :=
  (P.chart i).toOpenPartialHomeomorph.symm (s,(1 : G.carrier))

/-- Our change of section is σᵢ = σⱼ gᵢⱼ, so yⱼ = gᵢⱼ • yᵢ. -/
def transG (i j s : S.carrier) : G.carrier :=
  (P.chart j (frameAt P i s)).2

theorem frame_target (i s : S.carrier) (hi : s ∈ (baseCover P).U i) :
    (s,(1 : G.carrier)) ∈ (P.chart i).target := by
  rw [(P.chart i).target_eq]
  exact ⟨hi,Set.mem_univ _⟩

theorem chart_source (i : S.carrier) (x : R.carrier)
    (hx : P.projection.toFun x ∈ (baseCover P).U i) :
    x ∈ (P.chart i).source := by
  rw [(P.chart i).source_eq]
  exact hx

theorem frame_chart (i s : S.carrier) (hi : s ∈ (baseCover P).U i) :
    P.chart i (frameAt P i s) = (s,(1 : G.carrier)) :=
  (P.chart i).toOpenPartialHomeomorph.right_inv (frame_target P i s hi)

theorem frame_over (i s : S.carrier) (hi : s ∈ (baseCover P).U i) :
    P.projection.toFun (frameAt P i s) = s := by
  have hs : frameAt P i s ∈ (P.chart i).source :=
    (P.chart i).toOpenPartialHomeomorph.symm.map_source (frame_target P i s hi)
  exact ((P.chart i).proj_toFun _ hs).symm.trans
    (congrArg Prod.fst (frame_chart P i s hi))

theorem frame_change (i j s : S.carrier)
    (hi : s ∈ (baseCover P).U i) (hj : s ∈ (baseCover P).U j) :
    (P.right (transG P i j s)).toFun (frameAt P j s) = frameAt P i s := by
  have ei := frame_over P i s hi
  have ej := frame_over P j s hj
  have er : P.projection.toFun ((P.right (transG P i j s)).toFun (frameAt P j s)) = s :=
    (P.right_over _ _).trans ej
  have hi' := chart_source P j (frameAt P i s) (by rw [ei]; exact hj)
  have hj' := chart_source P j (frameAt P j s) (by rw [ej]; exact hj)
  have hr := chart_source P j ((P.right (transG P i j s)).toFun (frameAt P j s))
    (by rw [er]; exact hj)
  apply (P.chart j).toOpenPartialHomeomorph.injOn hr hi'
  apply Prod.ext
  · exact ((P.chart j).proj_toFun _ hr).trans
      (er.trans (ei.symm.trans ((P.chart j).proj_toFun _ hi').symm))
  · have h := P.right_label j (frameAt P j s) hj' (transG P i j s)
    simp only [frame_chart P j s hj,one_mul] at h
    exact h

theorem transG_cocycle (i j k s : S.carrier)
    (hi : s ∈ (baseCover P).U i) (hj : s ∈ (baseCover P).U j)
    (hk : s ∈ (baseCover P).U k) :
    transG P i k s = transG P j k s * transG P i j s := by
  have hx := chart_source P k (frameAt P j s)
    (by rw [frame_over P j s hj]; exact hk)
  have h := P.right_label k (frameAt P j s) hx (transG P i j s)
  rw [frame_change P i j s hi hj] at h
  exact h

theorem transG_hol (i j s : S.carrier)
    (hi : s ∈ (baseCover P).U i) (hj : s ∈ (baseCover P).U j) :
    MDifferentiableAt (modelI S) (modelI G) (transG P i j) s := by
  have e : MDifferentiableAt (modelI S) ((modelI S).prod (modelI G))
      (fun t : S.carrier => (t,(1 : G.carrier))) s :=
    mdifferentiableAt_id.prodMk mdifferentiableAt_const
  have d : MDifferentiableAt (modelI S) (modelI R) (frameAt P i) s :=
    (P.inverse i (s,1) (frame_target P i s hi)).comp s e
  have hx := chart_source P j (frameAt P i s)
    (by rw [frame_over P i s hi]; exact hj)
  have t : MDifferentiableAt (modelI R) (modelI G)
      (fun x : R.carrier => (P.chart j x).2) (frameAt P i s) :=
    mdifferentiableAt_snd.comp (frameAt P i s) (P.forward j _ hx)
  exact t.comp s d

end PrincipalFrames

def innerMap (G : ComplexManifold.{u}) [Group G.carrier] (g z : G.carrier) :=
  g * z * g⁻¹

def adjoint (G : ComplexManifold.{u}) [Group G.carrier] (g : G.carrier) :
    G.model →L[ℂ] G.model :=
  td (modelI G) (modelI G) (innerMap G g) 1

def logarithmic (S G : ComplexManifold.{u}) [Group G.carrier]
    (f : S.carrier → G.carrier) (s : S.carrier) : S.model →L[ℂ] G.model :=
  td (modelI S) (modelI G) (fun t => f t * (f s)⁻¹) s

theorem inner_hol (P : PrincipalGeometry R S G) (g x : G.carrier) :
    MDifferentiableAt (modelI G) (modelI G) (innerMap G g) x := by
  have c : MDifferentiableAt (modelI G) (modelI G) (fun _ => g) x :=
    mdifferentiableAt_const
  have d : MDifferentiableAt (modelI G) (modelI G) id x := mdifferentiableAt_id
  have e : MDifferentiableAt (modelI G) (modelI G) (fun y => g * y) x :=
    (P.mul_hol _).comp x (c.prodMk d)
  have k : MDifferentiableAt (modelI G) (modelI G) (fun _ => g⁻¹) x :=
    mdifferentiableAt_const
  exact (P.mul_hol _).comp x (e.prodMk k)

theorem multiply_constant (P : PrincipalGeometry R S G)
    {f : S.carrier → G.carrier} {s : S.carrier}
    (hf : MDifferentiableAt (modelI S) (modelI G) f s) (g : G.carrier) :
    MDifferentiableAt (modelI S) (modelI G) (fun t => f t * g) s := by
  have c : MDifferentiableAt (modelI S) (modelI G) (fun _ => g) s :=
    mdifferentiableAt_const
  exact (P.mul_hol _).comp s (hf.prodMk c)

theorem multiply_at_one (P : PrincipalGeometry R S G)
    {a b : S.carrier → G.carrier} {s : S.carrier}
    (ha : MDifferentiableAt (modelI S) (modelI G) a s)
    (hb : MDifferentiableAt (modelI S) (modelI G) b s)
    (ea : a s = 1) (eb : b s = 1) (v : S.model) :
    td (modelI S) (modelI G) (fun t => a t * b t) s v =
      td (modelI S) (modelI G) a s v + td (modelI S) (modelI G) b s v := by
  let m : G.carrier × G.carrier → G.carrier := fun z => z.1 * z.2
  let L := td ((modelI G).prod (modelI G)) (modelI G) m (1,1)
  have d (r q : S.carrier → G.carrier)
      (hr : MDifferentiableAt (modelI S) (modelI G) r s)
      (hq : MDifferentiableAt (modelI S) (modelI G) q s)
      (er : r s = 1) (eq : q s = 1) :
      td (modelI S) (modelI G) (fun t => r t * q t) s v =
        L (td (modelI S) (modelI G) r s v,td (modelI S) (modelI G) q s v) := by
    have e := td_comp (hr.prodMk hq) (P.mul_hol (r s,q s)) v
    rw [td_pair hr hq] at e
    change td (modelI S) (modelI G) (fun t => r t * q t) s v =
      td ((modelI G).prod (modelI G)) (modelI G) m (r s,q s)
        (td (modelI S) (modelI G) r s v,td (modelI S) (modelI G) q s v) at e
    rw [er,eq] at e
    exact e
  have c : MDifferentiableAt (modelI S) (modelI G) (fun _ => (1 : G.carrier)) s :=
    mdifferentiableAt_const
  have da : L (td (modelI S) (modelI G) a s v,0) =
      td (modelI S) (modelI G) a s v := by
    simpa only [mul_one,differential_const S G s 1 v] using
      (d a (fun _ => 1) ha c ea rfl).symm
  have db : L (0,td (modelI S) (modelI G) b s v) =
      td (modelI S) (modelI G) b s v := by
    simpa only [one_mul,differential_const S G s 1 v] using
      (d (fun _ => 1) b c hb rfl eb).symm
  have pair (u w : G.model) : (u,(0 : G.model)) + (0,w) = (u,w) := by
    apply Prod.ext <;> simp
  rw [d a b ha hb ea eb]
  calc
    _ = L (td (modelI S) (modelI G) a s v,0) +
        L (0,td (modelI S) (modelI G) b s v) := by rw [← map_add,pair]
    _ = _ := congrArg₂ (· + ·) da db

theorem logarithmic_product (P : PrincipalGeometry R S G)
    {f g : S.carrier → G.carrier} {s : S.carrier}
    (hf : MDifferentiableAt (modelI S) (modelI G) f s)
    (hg : MDifferentiableAt (modelI S) (modelI G) g s) (v : S.model) :
    logarithmic S G (fun t => f t * g t) s v =
      logarithmic S G f s v + adjoint G (f s) (logarithmic S G g s v) := by
  let a : S.carrier → G.carrier := fun t => f t * (f s)⁻¹
  let b : S.carrier → G.carrier := fun t => g t * (g s)⁻¹
  have da : MDifferentiableAt (modelI S) (modelI G) a s := multiply_constant P hf _
  have db : MDifferentiableAt (modelI S) (modelI G) b s := multiply_constant P hg _
  have dc := inner_hol P (f s) (b s)
  have ea : a s = 1 := mul_inv_cancel _
  have eb : b s = 1 := mul_inv_cancel _
  have ec : (innerMap G (f s) ∘ b) s = 1 := by
    change f s * b s * (f s)⁻¹ = 1
    rw [eb,mul_one,mul_inv_cancel]
  have e : (fun t => f t * g t * (f s * g s)⁻¹) =
      (fun t => a t * (innerMap G (f s) ∘ b) t) := by
    funext t
    dsimp only [a,b,innerMap,Function.comp_apply]
    group
  change td (modelI S) (modelI G) (fun t => f t * g t * (f s * g s)⁻¹) s v =
    td (modelI S) (modelI G) a s v + adjoint G (f s) (td (modelI S) (modelI G) b s v)
  rw [e,multiply_at_one P da (dc.comp s db) ea ec v,td_comp db dc,eb] <;> rfl

theorem logarithmic_hol (P : PrincipalGeometry R S G) (f : S.carrier → G.carrier)
    (p : S.model → S.carrier) (x : S.model) (hp : Plot S p x)
    (hf : ∀ᶠ s in 𝓝 (p x), MDifferentiableAt (modelI S) (modelI G) f s)
    (v : S.model) (L : G.model →ₗ[ℂ] ℂ) :
    DifferentiableAt ℂ (fun z => L (logarithmic S G f (p z)
      (td 𝓘(ℂ,S.model) (modelI S) p z v))) x := by
  let q := f ∘ p
  have nf := hp.self_of_nhds.continuousAt.tendsto.eventually hf
  have nq : ∀ᶠ z in 𝓝 x, MDifferentiableAt 𝓘(ℂ,S.model) (modelI G) q z := by
    filter_upwards [hp,nf] with z h₁ h₂
    exact h₂.comp z h₁
  let m : S.model × S.model → G.carrier := fun z => q z.1 * (q z.2)⁻¹
  have nm : ∀ᶠ z in 𝓝 (x,x),
      MDifferentiableAt 𝓘(ℂ,S.model × S.model) (modelI G) m z := by
    filter_upwards [fst_near nq x,snd_near nq x] with z h₁ h₂
    have dfst : MDifferentiableAt 𝓘(ℂ,S.model × S.model) 𝓘(ℂ,S.model)
        Prod.fst z :=
      (ContinuousLinearMap.fst ℂ S.model S.model).differentiableAt.mdifferentiableAt
    have dsnd : MDifferentiableAt 𝓘(ℂ,S.model × S.model) 𝓘(ℂ,S.model)
        Prod.snd z :=
      (ContinuousLinearMap.snd ℂ S.model S.model).differentiableAt.mdifferentiableAt
    have a := h₁.comp z dfst
    have b := h₂.comp z dsnd
    exact (P.mul_hol _).comp z (a.prodMk ((P.inv_hol _).comp z b))
  have hm : m (x,x) ∈ (chartAt G.model (1 : G.carrier)).source := by
    change q x * (q x)⁻¹ ∈ (chartAt G.model (1 : G.carrier)).source
    rw [mul_inv_cancel]
    exact mem_chart_source _ _
  have n : ∀ᶠ z in 𝓝 (x,x), DifferentiableAt ℂ (encode G 1 ∘ m) z := by
    filter_upwards [nm,nm.self_of_nhds.continuousAt
      ((chartAt G.model (1 : G.carrier)).open_source.mem_nhds hm)] with z hz he
    exact mdifferentiableAt_iff_differentiableAt.mp ((encode_hol G he).comp z hz)
  have d := partial_holomorphic (encode G 1 ∘ m) id x v differentiableAt_id n
  let K := td 𝓘(ℂ,G.model) (modelI G) (decode G 1) 0
  have h := (L.toContinuousLinearMap.comp K).differentiableAt.comp x d
  apply h.congr_of_eventuallyEq
  filter_upwards [hp,nf] with z hz hfz
  let r : S.carrier → G.carrier := fun t => f t * (f (p z))⁻¹
  have dr : MDifferentiableAt (modelI S) (modelI G) r (p z) :=
    multiply_constant P hfz _
  have er : r (p z) = 1 := mul_inv_cancel _
  have de : MDifferentiableAt (modelI G) 𝓘(ℂ,G.model) (encode G 1) (r (p z)) := by
    rw [er]
    exact encode_hol G (mem_chart_source G.model (1 : G.carrier))
  change L (td (modelI S) (modelI G) r (p z) (td 𝓘(ℂ,S.model) (modelI S) p z v)) =
    L (td 𝓘(ℂ,G.model) (modelI G) (decode G 1) 0
      (td 𝓘(ℂ,S.model) 𝓘(ℂ,G.model) (encode G 1 ∘ (r ∘ p)) z v))
  rw [td_comp (dr.comp z hz) de,td_comp hz dr]
  simp only [Function.comp_apply,er,chart_cancel]

end NzLean.ComplexGeometry.Theorem237
end
