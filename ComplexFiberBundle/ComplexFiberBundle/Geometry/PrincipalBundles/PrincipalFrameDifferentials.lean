import ComplexFiberBundle.Geometry.PrincipalBundles.PrincipalTangentSplitting
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Prod

noncomputable section

open Filter
open scoped Manifold Topology
open NonlinearHodge NonlinearHodge.PaperGeometry
open NonlinearHodge.PaperGeometry.FlatCharts
open NonlinearHodge.PaperGeometry.FlatCharts.PrincipalGeometry

set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6
set_option maxHeartbeats 2700000

namespace NzLean.HolomorphicConnections

/- Source — Holomorphic connections, §3, Corollary 3.2, line 1106.
   This is the local principal connection and descent step in the associated
   bundle construction. The transition goes from frame j to frame i, so
   σⱼ = σᵢ gᵢⱼ. The vertical graph has the negative sign. -/

universe u w

abbrev MI (M : ComplexManifold.{u}) := 𝓘(ℂ,M.model)

abbrev TLin (M N : ComplexManifold.{u}) := M.model →L[ℂ] N.model

/-- The manifold differential expressed on the underlying tangent models.
   This keeps the model types explicit in sums of tangent vectors. -/
def modelD (M N : ComplexManifold.{u}) (f : M.carrier → N.carrier)
    (x : M.carrier) : TLin M N :=
  mfderiv (MI M) (MI N) f x

theorem modelD_id (M : ComplexManifold.{u}) (x : M.carrier) (v : M.model) :
    modelD M M id x v = v := by
  unfold modelD
  rw [mfderiv_id] <;> rfl

theorem modelD_comp_self (M : ComplexManifold.{u}) (f k : M.carrier → M.carrier)
    (x : M.carrier) (hf : MDifferentiableAt (MI M) (MI M) f x)
    (hk : MDifferentiableAt (MI M) (MI M) k (f x)) (v : M.model) :
    modelD M M (k ∘ f) x v = modelD M M k (f x) (modelD M M f x v) := by
  have m := mfderiv_comp x hk hf
  exact congrArg (fun L : TLin M M => L v) m

def inverseConjugation (M : ComplexManifold.{u}) [Group M.carrier]
    (g z : M.carrier) : M.carrier := g⁻¹ * (z * g)

/-- The differential at the identity of conjugation by g⁻¹. -/
def adInv (M : ComplexManifold.{u}) [Group M.carrier]
    (g : M.carrier) : TLin M M :=
  modelD M M (inverseConjugation M g) 1

def leftD (M : ComplexManifold.{u}) [Group M.carrier]
    (g z : M.carrier) : TLin M M :=
  modelD M M (fun y : M.carrier => g * y) z

/-- The left logarithmic derivative g⁻¹ dg. -/
def leftLog (S M : ComplexManifold.{u}) [Group M.carrier]
    (g : S.carrier → M.carrier) (s : S.carrier) : TLin S M :=
  (leftD M (g s)⁻¹ (g s)).comp (modelD S M g s)

theorem rightAtOne (M : ComplexManifold.{u}) [Group M.carrier] (v : M.model) :
    rightTangent M 1 v = v := by
  change modelD M M (fun z : M.carrier => z * 1) 1 v = v
  have e : (fun z : M.carrier => z * 1) = id := funext (fun z => mul_one z)
  rw [e, modelD_id]

section GroupCalculus

variable {X B G : ComplexManifold.{u}} [Group G.carrier]
  (P : PrincipalGeometry X B G)

include P in
theorem holLeft (g z : G.carrier) :
    MDifferentiableAt (MI G) (MI G) (fun y : G.carrier => g * y) z := by
  have hc : MDifferentiableAt (MI G) (MI G) (fun _ : G.carrier => g) z :=
    mdifferentiableAt_const
  have hi : MDifferentiableAt (MI G) (MI G) (id : G.carrier → G.carrier) z :=
    mdifferentiableAt_id
  exact (P.mul_hol (g, z)).comp z (hc.prodMk hi)

include P in
theorem adInv_mul (g h : G.carrier) (v : G.model) :
    adInv G (g * h) v = adInv G h (adInv G g v) := by
  have hol (a z : G.carrier) :
      MDifferentiableAt (MI G) (MI G) (inverseConjugation G a) z :=
    (holLeft P a⁻¹ (z * a)).comp z (P.rightMultiplication_holomorphic a z)
  have e : inverseConjugation G (g * h) =
      inverseConjugation G h ∘ inverseConjugation G g := by
    funext z
    change (g * h)⁻¹ * (z * (g * h)) = h⁻¹ * ((g⁻¹ * (z * g)) * h)
    simp only [mul_inv_rev, mul_assoc]
  have e1 : inverseConjugation G g 1 = 1 := by
    change g⁻¹ * (1 * g) = 1
    rw [one_mul, inv_mul_cancel]
  have m := modelD_comp_self G (inverseConjugation G g) (inverseConjugation G h)
    1 (hol g 1) (hol h (inverseConjugation G g 1)) v
  rw [← e, e1] at m
  exact m

include P in
theorem adInv_factor (g : G.carrier) (v : G.model) :
    adInv G g v = leftD G g⁻¹ g (rightTangent G g v) := by
  have k : adInv G g v = leftD G g⁻¹ (1 * g) (rightTangent G g v) :=
    modelD_comp_self G (fun y => y * g) (fun y => g⁻¹ * y) 1
      (P.rightMultiplication_holomorphic g 1) (holLeft P g⁻¹ (1 * g)) v
  rw [one_mul] at k
  exact k

include P in
theorem cancelLeftD (g z : G.carrier) (v : G.model) :
    leftD G g⁻¹ (g * z) (leftD G g z v) = v := by
  have e : (fun y : G.carrier => g⁻¹ * y) ∘ (fun y => g * y) = id := by
    funext y
    change g⁻¹ * (g * y) = y
    rw [← mul_assoc, inv_mul_cancel, one_mul]
  have m := modelD_comp_self G (fun y => g * y) (fun y => g⁻¹ * y) z
    (holLeft P g z) (holLeft P g⁻¹ (g * z)) v
  rw [e, modelD_id] at m
  exact m.symm

include P in
theorem affineTangent (g : G.carrier) (d x y : G.model) :
    d + leftD G g 1 (-y) = -(rightTangent G g x) ↔
      y = adInv G g x + leftD G g⁻¹ g d := by
  have cancel (v : G.model) : leftD G g⁻¹ g (leftD G g 1 v) = v := by
    simpa only [mul_one] using cancelLeftD P g 1 v
  have inj : Function.Injective (leftD G g⁻¹ g) := by
    have h : Function.LeftInverse (leftD G (g⁻¹)⁻¹ (g⁻¹ * g)) (leftD G g⁻¹ g) :=
      cancelLeftD P g⁻¹ g
    exact h.injective
  have alg (a b : G.model) : a + -y = -b ↔ y = b + a := by
    rw [← sub_eq_add_neg, sub_eq_iff_eq_add, add_comm (-b) y,
      ← sub_eq_add_neg, eq_sub_iff_add_eq, add_comm a b, eq_comm]
  rw [adInv_factor P g x]
  refine Iff.trans ?_ (alg (leftD G g⁻¹ g d) (leftD G g⁻¹ g (rightTangent G g x)))
  constructor
  · intro h
    have k := congrArg (leftD G g⁻¹ g) h
    rw [map_add, cancel, map_neg] at k
    exact k
  · intro h
    apply inj
    rw [map_add, cancel, map_neg]
    exact h

include P in
/-- Differentiate the actual change of frame at the identity of the fiber,
    keeping both summands in the tangent space at g(s). -/
theorem frameAtOne {t : B.carrier → G.carrier} {s : B.carrier}
    (ht : MDifferentiableAt (MI B) (MI G) t s)
    (v : B.model) (w : G.model) :
    mfderiv ((MI B).prod (MI G)) ((MI B).prod (MI G))
      (changeFrame t) (s, 1) (v, w) =
      (v, modelD B G t s v + leftD G (t s) 1 w) := by
  let f : B.carrier → G.carrier := fun b => t b * 1
  let l : G.carrier → G.carrier := fun z => t s * z
  have hf : MDifferentiableAt (MI B) (MI G) f s :=
    (P.rightMultiplication_holomorphic 1 (t s)).comp s ht
  have hl : MDifferentiableAt (MI G) (MI G) l 1 := holLeft P (t s) 1
  have hid : MDifferentiableAt (MI B) (MI B) (id : B.carrier → B.carrier) s :=
    mdifferentiableAt_id
  have hc : MDifferentiableAt (MI G) (MI B) (fun _ : G.carrier => s) 1 :=
    mdifferentiableAt_const
  have hb := hid.mfderiv_prod hf
  have hg := hc.mfderiv_prod hl
  erw [mfderiv_prod_eq_add_apply (P.changeFrame_holomorphic (q := (s, 1)) ht)]
  let db : B.model × G.model := mfderiv (MI B) ((MI B).prod (MI G))
    (fun b => (id b, f b)) s v
  let dg : B.model × G.model := mfderiv (MI G) ((MI B).prod (MI G))
    (fun z => (s, l z)) 1 w
  change db + dg = _
  dsimp only [db, dg]
  rw [hb, hg, mfderiv_id, mfderiv_const]
  change (v + 0, modelD B G f s v + leftD G (t s) 1 w) = _
  have ef : f = t := funext (fun b => mul_one (t b))
  rw [add_zero, ef]

end GroupCalculus

variable {X B G : ComplexManifold.{u}} [Group G.carrier]

/-- The chosen sections are specified by their holomorphic principal
    trivializations on an arbitrary indexed open cover. The inverse chart
    at (s,1) is the section. All identities are restricted to the domains
    on which these trivializations are defined. -/
structure PrincipalAtlas (P : PrincipalGeometry X B G) (ι : Type w) where
  U : ι → Set B.carrier
  openSet : ∀ i, IsOpen (U i)
  cover : ∀ s : B.carrier, ∃ i, s ∈ U i
  fiber : ι → X.carrier → G.carrier
  point : ι → B.carrier × G.carrier → X.carrier
  over : ∀ (i : ι) (q : B.carrier × G.carrier), q.1 ∈ U i →
    P.projection.toFun (point i q) = q.1
  fiberPoint : ∀ (i : ι) (q : B.carrier × G.carrier), q.1 ∈ U i →
    fiber i (point i q) = q.2
  pointBack : ∀ (i : ι) (x : X.carrier), P.projection.toFun x ∈ U i →
    point i (P.projection.toFun x, fiber i x) = x
  act : ∀ (i : ι) (x : X.carrier), P.projection.toFun x ∈ U i →
    ∀ g : G.carrier, fiber i ((P.right g).toFun x) = fiber i x * g
  fwd : ∀ (i : ι) (x : X.carrier), P.projection.toFun x ∈ U i →
    MDifferentiableAt (MI X) ((MI B).prod (MI G))
      (fun y => (P.projection.toFun y, fiber i y)) x
  bwd : ∀ (i : ι) (q : B.carrier × G.carrier), q.1 ∈ U i →
    MDifferentiableAt ((MI B).prod (MI G)) (MI X) (point i) q

/-- A complex-linear splitting of the differential of the bundle projection.
    The tangent spaces have the underlying types of their models. -/
def SplitsProjection (P : PrincipalGeometry X B G) (H : X.carrier → TLin B X) : Prop :=
  ∀ (x : X.carrier) (v : B.model),
    mfderiv (MI X) (MI B) P.projection.toFun x (H x v) = v

def pushLift (P : PrincipalGeometry X B G) (g : G.carrier) (x : X.carrier)
    (L : TLin B X) : TLin B X :=
  (mfderiv (MI X) (MI X) (P.right g).toFun x).comp L

def InvariantLift (P : PrincipalGeometry X B G) (H : X.carrier → TLin B X) : Prop :=
  ∀ (g : G.carrier) (x : X.carrier), pushLift P g x (H x) = H ((P.right g).toFun x)

abbrev FiberOver (P : PrincipalGeometry X B G) (s : B.carrier) :=
  {x : X.carrier // P.projection.toFun x = s}

def moveInFiber (P : PrincipalGeometry X B G) {s : B.carrier}
    (x : FiberOver P s) (g : G.carrier) : FiberOver P s :=
  ⟨(P.right g).toFun x.val, (P.right_over g x.val).trans x.property⟩

/-- The associated fiber of Ω ⊗ ad P, realized as equivariant covectors
    on the principal torsor over s. The Lie algebra is the tangent space
    of G at the identity. -/
abbrev AdjointCotangent (P : PrincipalGeometry X B G) (s : B.carrier) :=
  {A : FiberOver P s → TLin B G //
    ∀ (x : FiberOver P s) (g : G.carrier) (v : B.model),
      A (moveInFiber P x g) v = adInv G g (A x v)}

abbrev AdjointField (P : PrincipalGeometry X B G) :=
  (s : B.carrier) → AdjointCotangent P s

namespace PrincipalAtlas

variable {ι : Type w} {P : PrincipalGeometry X B G} (F : PrincipalAtlas P ι)

def chart (i : ι) (x : X.carrier) : B.carrier × G.carrier :=
  (P.projection.toFun x, F.fiber i x)

def dchart (i : ι) (x : X.carrier) : X.model →L[ℂ] (B.model × G.model) :=
  mfderiv (MI X) ((MI B).prod (MI G)) (F.chart i) x

def sigma (i : ι) (s : B.carrier) : X.carrier := F.point i (s, 1)

def transition (i j : ι) (s : B.carrier) : G.carrier := F.fiber i (F.sigma j s)

theorem holChart (i : ι) (x : X.carrier) (hx : P.projection.toFun x ∈ F.U i) :
    MDifferentiableAt (MI X) ((MI B).prod (MI G)) (F.chart i) x := F.fwd i x hx

theorem overSigma (i : ι) (s : B.carrier) (hs : s ∈ F.U i) :
    P.projection.toFun (F.sigma i s) = s := F.over i (s, 1) hs

theorem fiberSigma (i : ι) (s : B.carrier) (hs : s ∈ F.U i) :
    F.fiber i (F.sigma i s) = 1 := F.fiberPoint i (s, 1) hs

theorem holSigma (i : ι) (s : B.carrier) (hs : s ∈ F.U i) :
    MDifferentiableAt (MI B) (MI X) (F.sigma i) s := by
  have h : MDifferentiableAt (MI B) ((MI B).prod (MI G))
      (fun z : B.carrier => (z, (1 : G.carrier))) s :=
    mdifferentiableAt_id.prodMk mdifferentiableAt_const
  exact (F.bwd i (s, 1) hs).comp s h

theorem point_eq (i : ι) (s : B.carrier) (hs : s ∈ F.U i) (g : G.carrier) :
    F.point i (s, g) = (P.right g).toFun (F.sigma i s) := by
  let x := F.sigma i s
  have hx : P.projection.toFun x = s := F.overSigma i s hs
  have hxi : P.projection.toFun x ∈ F.U i := by
    rw [hx]
    exact hs
  have hy : P.projection.toFun ((P.right g).toFun x) = s := (P.right_over g x).trans hx
  have hg : F.fiber i x = 1 := F.fiberSigma i s hs
  have hv : F.fiber i ((P.right g).toFun x) = g := by
    rw [F.act i x hxi g, hg, one_mul]
  have hyi : P.projection.toFun ((P.right g).toFun x) ∈ F.U i := by
    rw [hy]
    exact hs
  have k := F.pointBack i ((P.right g).toFun x) hyi
  rw [hy, hv] at k
  exact k

theorem recover (i : ι) (x : X.carrier) (hx : P.projection.toFun x ∈ F.U i) :
    (P.right (F.fiber i x)).toFun (F.sigma i (P.projection.toFun x)) = x :=
  (F.point_eq i (P.projection.toFun x) hx (F.fiber i x)).symm.trans (F.pointBack i x hx)

theorem section_change (i j : ι) (s : B.carrier) (hi : s ∈ F.U i) (hj : s ∈ F.U j) :
    F.sigma j s = (P.right (F.transition i j s)).toFun (F.sigma i s) := by
  have e := F.overSigma j s hj
  have h : P.projection.toFun (F.sigma j s) ∈ F.U i := by
    rw [e]
    exact hi
  have k := F.recover i (F.sigma j s) h
  rw [e] at k
  exact k.symm

theorem holTransition (i j : ι) (s : B.carrier) (hi : s ∈ F.U i) (hj : s ∈ F.U j) :
    MDifferentiableAt (MI B) (MI G) (F.transition i j) s := by
  have hx : P.projection.toFun (F.sigma j s) ∈ F.U i := by
    rw [F.overSigma j s hj]
    exact hi
  have h : MDifferentiableAt (MI X) (MI G) (F.fiber i) (F.sigma j s) :=
    mdifferentiableAt_snd.comp (F.sigma j s) (F.holChart i (F.sigma j s) hx)
  exact h.comp s (F.holSigma j s hj)

theorem changeFiber (i j : ι) (x : X.carrier)
    (hi : P.projection.toFun x ∈ F.U i) (hj : P.projection.toFun x ∈ F.U j) :
    F.fiber i x = F.transition i j (P.projection.toFun x) * F.fiber j x := by
  have h : P.projection.toFun (F.sigma j (P.projection.toFun x)) ∈ F.U i := by
    rw [F.overSigma j _ hj]
    exact hi
  exact (congrArg (F.fiber i) (F.recover j x hj).symm).trans
    (F.act i (F.sigma j (P.projection.toFun x)) h (F.fiber j x))

theorem nearby (i : ι) (x : X.carrier) (hx : P.projection.toFun x ∈ F.U i) :
    ∀ᶠ y in 𝓝 x, P.projection.toFun y ∈ F.U i := by
  have h : MDifferentiableAt (MI X) (MI B) P.projection.toFun x :=
    mdifferentiableAt_fst.comp x (F.holChart i x hx)
  exact h.continuousAt.preimage_mem_nhds ((F.openSet i).mem_nhds hx)

theorem dchart_fst (i : ι) (x : X.carrier) (hx : P.projection.toFun x ∈ F.U i)
    (u : X.model) :
    (F.dchart i x u).1 = mfderiv (MI X) (MI B) P.projection.toFun x u := by
  have h : MDifferentiableAt ((MI B).prod (MI G)) (MI B)
      (Prod.fst : B.carrier × G.carrier → B.carrier) (F.chart i x) := mdifferentiableAt_fst
  have m := mfderiv_comp x h (F.holChart i x hx)
  rw [mfderiv_fst] at m
  exact (congrArg (fun L : TLin X B => L u) m).symm

theorem dchart_injective (i : ι) (x : X.carrier) (hx : P.projection.toFun x ∈ F.U i) :
    Function.Injective (F.dchart i x) := by
  have germ : F.point i ∘ F.chart i =ᶠ[𝓝 x] id := by
    filter_upwards [F.nearby i x hx] with y hy
    exact F.pointBack i y hy
  have m := germ.mfderiv_eq (I := MI X) (I' := MI X)
  rw [mfderiv_comp x (F.bwd i (F.chart i x) hx) (F.holChart i x hx), mfderiv_id] at m
  have h : Function.LeftInverse
      (mfderiv ((MI B).prod (MI G)) (MI X) (F.point i) (F.chart i x)) (F.dchart i x) := by
    intro u
    exact congrArg (fun L : TLin X X => L u) m
  exact h.injective

theorem dchart_point (i : ι) (x : X.carrier) (hx : P.projection.toFun x ∈ F.U i)
    (u : B.model × G.model) :
    F.dchart i x (mfderiv ((MI B).prod (MI G)) (MI X) (F.point i) (F.chart i x) u) = u := by
  let q := F.chart i x
  have hq : q.1 ∈ F.U i := hx
  have hc : ContinuousAt (Prod.fst : B.carrier × G.carrier → B.carrier) q := continuousAt_fst
  have near : ∀ᶠ p in 𝓝 q, p.1 ∈ F.U i :=
    hc.preimage_mem_nhds ((F.openSet i).mem_nhds hq)
  have germ : F.chart i ∘ F.point i =ᶠ[𝓝 q] id := by
    filter_upwards [near] with p hp
    exact Prod.ext (F.over i p hp) (F.fiberPoint i p hp)
  have back : F.point i q = x := F.pointBack i x hx
  have h : P.projection.toFun (F.point i q) ∈ F.U i := by
    rw [back]
    exact hx
  have m := germ.mfderiv_eq (I := (MI B).prod (MI G)) (I' := (MI B).prod (MI G))
  rw [mfderiv_comp q (F.holChart i (F.point i q) h) (F.bwd i q hq), mfderiv_id] at m
  have k : F.dchart i (F.point i q)
      (mfderiv ((MI B).prod (MI G)) (MI X) (F.point i) q u) = u :=
    congrArg (fun L : (B.model × G.model) →L[ℂ] (B.model × G.model) => L u) m
  rw [back] at k
  exact k

/-- In an equivariant chart the right action differentiates to the identity
    on the base and the differential of right multiplication on the fiber. -/
theorem dchart_action (i : ι) (x : X.carrier) (hx : P.projection.toFun x ∈ F.U i)
    (g : G.carrier) (u : X.model) :
    F.dchart i ((P.right g).toFun x) (mfderiv (MI X) (MI X) (P.right g).toFun x u) =
      ((F.dchart i x u).1, modelD G G (fun z : G.carrier => z * g)
        (F.fiber i x) (F.dchart i x u).2) := by
  let R : G.carrier → G.carrier := fun z => z * g
  let T : B.carrier × G.carrier → B.carrier × G.carrier := fun p => (p.1, R p.2)
  let q := F.chart i x
  have h1 : MDifferentiableAt ((MI B).prod (MI G)) (MI B)
      (Prod.fst : B.carrier × G.carrier → B.carrier) q := mdifferentiableAt_fst
  have h2 : MDifferentiableAt ((MI B).prod (MI G)) (MI G)
      (Prod.snd : B.carrier × G.carrier → G.carrier) q := mdifferentiableAt_snd
  have hr : MDifferentiableAt (MI G) (MI G) R q.2 := P.rightMultiplication_holomorphic g q.2
  have ht : MDifferentiableAt ((MI B).prod (MI G)) ((MI B).prod (MI G)) T q :=
    h1.prodMk (hr.comp q h2)
  have hy : P.projection.toFun ((P.right g).toFun x) ∈ F.U i := by
    rw [P.right_over g x]
    exact hx
  have germ : F.chart i ∘ (P.right g).toFun =ᶠ[𝓝 x] T ∘ F.chart i := by
    filter_upwards [F.nearby i x hx] with y hy'
    exact Prod.ext (P.right_over g y) (F.act i y hy' g)
  have m := germ.mfderiv_eq (I := MI X) (I' := (MI B).prod (MI G))
  rw [mfderiv_comp x (F.holChart i _ hy) ((P.right g).holomorphic x),
    mfderiv_comp x ht (F.holChart i x hx)] at m
  have k := congrArg (fun A : X.model →L[ℂ] (B.model × G.model) => A u) m
  refine k.trans ?_
  change mfderiv ((MI B).prod (MI G)) ((MI B).prod (MI G))
    (fun p : B.carrier × G.carrier => (p.1, (R ∘ Prod.snd) p)) q (F.dchart i x u) = _
  rw [h1.mfderiv_prod (hr.comp q h2), mfderiv_fst, mfderiv_comp q hr h2,
    mfderiv_snd] <;> rfl

theorem dchart_change (i j : ι) (s : B.carrier) (hi : s ∈ F.U i) (hj : s ∈ F.U j)
    (u : X.model) (v : B.model) (w : G.model)
    (hu : F.dchart j (F.sigma j s) u = (v, w)) :
    F.dchart i (F.sigma j s) u =
      (v, modelD B G (F.transition i j) s v + leftD G (F.transition i j s) 1 w) := by
  let x := F.sigma j s
  let t := F.transition i j
  have ex : P.projection.toFun x = s := F.overSigma j s hj
  have hxi : P.projection.toFun x ∈ F.U i := by
    rw [ex]
    exact hi
  have hxj : P.projection.toFun x ∈ F.U j := by
    rw [ex]
    exact hj
  have eq : F.chart j x = (s, 1) := Prod.ext ex (F.fiberSigma j s hj)
  have germ : F.chart i =ᶠ[𝓝 x] changeFrame t ∘ F.chart j := by
    filter_upwards [F.nearby i x hxi, F.nearby j x hxj] with y yi yj
    exact Prod.ext rfl (F.changeFiber i j y yi yj)
  have ht : MDifferentiableAt (MI B) (MI G) t s := F.holTransition i j s hi hj
  have ht' : MDifferentiableAt (MI B) (MI G) t (F.chart j x).1 := by
    rw [eq]
    exact ht
  have m := germ.mfderiv_eq (I := MI X) (I' := (MI B).prod (MI G))
  rw [mfderiv_comp x (P.changeFrame_holomorphic (q := F.chart j x) ht')
    (F.holChart j x hxj)] at m
  have k := congrArg (fun A : X.model →L[ℂ] (B.model × G.model) => A u) m
  refine k.trans ?_
  let D (q : B.carrier × G.carrier) : (B.model × G.model) →L[ℂ] (B.model × G.model) :=
    mfderiv ((MI B).prod (MI G)) ((MI B).prod (MI G)) (changeFrame t) q
  change D (F.chart j x) (F.dchart j (F.sigma j s) u) = _
  rw [hu, eq]
  exact frameAtOne P ht v w

/-- The graph of a horizontal lift in a principal trivialization. -/
def Graph (i : ι) (x : X.carrier) (a : TLin B G) (L : TLin B X) : Prop :=
  ∀ v : B.model, F.dchart i x (L v) = (v, -(rightTangent G (F.fiber i x) (a v)))

def seed (i : ι) (x : X.carrier) (a : TLin B G) : TLin B X :=
  let R : TLin G G := modelD G G (fun z : G.carrier => z * F.fiber i x) 1
  let A : B.model →L[ℂ] (B.model × G.model) :=
    (ContinuousLinearMap.id ℂ B.model).prod (-(R.comp a))
  (mfderiv ((MI B).prod (MI G)) (MI X) (F.point i) (F.chart i x)).comp A

theorem seed_graph (i : ι) (x : X.carrier) (hx : P.projection.toFun x ∈ F.U i)
    (a : TLin B G) : F.Graph i x a (F.seed i x a) := by
  intro v
  exact F.dchart_point i x hx (v, -(rightTangent G (F.fiber i x) (a v)))

theorem graph_unique (i : ι) (x : X.carrier) (hx : P.projection.toFun x ∈ F.U i)
    {a : TLin B G} {L K : TLin B X} (h : F.Graph i x a L) (k : F.Graph i x a K) : L = K := by
  apply ContinuousLinearMap.ext
  intro v
  exact F.dchart_injective i x hx ((h v).trans (k v).symm)

theorem push_graph (i : ι) (x : X.carrier) (hx : P.projection.toFun x ∈ F.U i)
    (g : G.carrier) {a : TLin B G} {L : TLin B X} (h : F.Graph i x a L) :
    F.Graph i ((P.right g).toFun x) a (pushLift P g x L) := by
  intro v
  change F.dchart i ((P.right g).toFun x)
    (mfderiv (MI X) (MI X) (P.right g).toFun x (L v)) = _
  rw [F.dchart_action i x hx g (L v), h v, F.act i x hx g]
  change (v, modelD G G (fun z : G.carrier => z * g) (F.fiber i x)
    (-(rightTangent G (F.fiber i x) (a v)))) = _
  rw [map_neg]
  exact congrArg (fun z : G.model => (v, -z)) (P.rightTangent_right (F.fiber i x) g (a v))

/-- At σⱼ(s) the two graph equations agree exactly when the left
    logarithmic derivative has positive sign in the gauge law. -/
theorem graph_law (i j : ι) (s : B.carrier) (hi : s ∈ F.U i) (hj : s ∈ F.U j)
    (a b : TLin B G) (L : TLin B X) (h : F.Graph j (F.sigma j s) b L) :
    F.Graph i (F.sigma j s) a L ↔
      ∀ v : B.model, b v = adInv G (F.transition i j s) (a v) +
        leftLog B G (F.transition i j) s v := by
  unfold Graph
  apply forall_congr'
  intro v
  have hv := h v
  rw [F.fiberSigma j s hj, rightAtOne G] at hv
  rw [F.dchart_change i j s hi hj (L v) v (-(b v)) hv]
  have k := affineTangent P (F.transition i j s)
    (modelD B G (F.transition i j) s v) (a v) (b v)
  constructor
  · intro e
    exact k.mp (congrArg Prod.snd e)
  · intro e
    exact congrArg (fun z : G.model => (v, z)) (k.mpr e)

/-- A family has no values outside its indicated domains. -/
abbrev Family := (i : ι) → (F.U i) → TLin B G

end PrincipalAtlas
end NzLean.HolomorphicConnections
end
