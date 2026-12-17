import ComplexFiberBundle.Geometry.KahlerFibrations.KahlerLiftCoefficientDerivatives
import ComplexFiberBundle.Geometry.ChernConnections.ChernConnection
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Abel

/-!
Li–Sheng, §4, Fiberwise Kähler metrics, Proposition 4.14.
The flatness criterion uses total reality of the coefficient span at each base point.

We use full-fiber unitary frames. A tangent field is recorded by its
coefficients in every fiber chart, with the tangent transition law and
zero extension outside chart targets. The two real horizontal lifts are
evaluated on half-coordinate vectors. Their vertical parts are precisely
v and w in the paper. Expanding their four real brackets gives the common
real and imaginary parts of the two complex curvatures.
-/

noncomputable section

open Complex Filter
open scoped Topology ContDiff Manifold ComplexConjugate
open NonlinearHodge.PaperGeometry
open NonlinearHodge.PaperGeometry.KahlerParallel (IsKahlerLiftAt)
open NzLean.ComplexGeometry.FiberDerivativeTransitionLaw (Vec axis)
open NzLean.RelativelyKahlerFibrations.KahlerLiftCoefficientDerivatives (IsAutAt)

namespace NzLean.RelativelyKahlerFibrations.Proposition414

set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6
set_option maxHeartbeats 2700000

abbrev Two (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :=
  V →L[ℝ] V →L[ℝ] ℝ

section Differential

variable {D U W : Type*}
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

private theorem dPlus {f g : D → W} {p : D}
    (hf : DifferentiableAt ℝ f p) (hg : DifferentiableAt ℝ g p) (u : D) :
    fderiv ℝ (fun t => f t + g t) p u =
      fderiv ℝ f p u + fderiv ℝ g p u :=
  DFunLike.congr_fun (hf.hasFDerivAt.add hg.hasFDerivAt).fderiv u

private theorem dMinus {f g : D → W} {p : D}
    (hf : DifferentiableAt ℝ f p) (hg : DifferentiableAt ℝ g p) (u : D) :
    fderiv ℝ (fun t => f t - g t) p u =
      fderiv ℝ f p u - fderiv ℝ g p u :=
  DFunLike.congr_fun (hf.hasFDerivAt.sub hg.hasFDerivAt).fderiv u

private theorem dEval {A : D → U →L[ℝ] W} {f : D → U} {p : D}
    (ha : DifferentiableAt ℝ A p) (hf : DifferentiableAt ℝ f p) (u : D) :
    fderiv ℝ (fun t => A t (f t)) p u =
      fderiv ℝ A p u (f p) + A p (fderiv ℝ f p u) := by
  have e := DFunLike.congr_fun (ha.hasFDerivAt.clm_apply hf.hasFDerivAt).fderiv u
  exact e.trans (add_comm _ _)

private theorem dFixed {A : D → U →L[ℝ] W} {p : D}
    (ha : DifferentiableAt ℝ A p) (v : U) (u : D) :
    fderiv ℝ (fun t => A t v) p u = fderiv ℝ A p u v := by
  let ev : (U →L[ℝ] W) →L[ℝ] W := (ContinuousLinearMap.id ℝ (U →L[ℝ] W)).flip v
  exact DFunLike.congr_fun (ev.hasFDerivAt.comp p ha.hasFDerivAt).fderiv u

private theorem dSnd {g : U → W} (p : D × U)
    (hg : DifferentiableAt ℝ g p.2) (u : D × U) :
    fderiv ℝ (fun t : D × U => g t.2) p u = fderiv ℝ g p.2 u.2 :=
  DFunLike.congr_fun
    (hg.hasFDerivAt.comp p (ContinuousLinearMap.snd ℝ D U).hasFDerivAt).fderiv u

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
  [NormedSpace ℝ V] [IsScalarTower ℝ ℂ V]

private theorem dScale {f : D → V} {p : D}
    (hf : DifferentiableAt ℝ f p) (q : ℂ) (u : D) :
    fderiv ℝ (fun t => q • f t) p u = q • fderiv ℝ f p u := by
  let J : V →L[ℝ] V := (q • ContinuousLinearMap.id ℂ V).restrictScalars ℝ
  exact DFunLike.congr_fun (J.hasFDerivAt.comp p hf.hasFDerivAt).fderiv u

private theorem dMix {f g : D → V} {p : D}
    (hf : DifferentiableAt ℝ f p) (hg : DifferentiableAt ℝ g p) (q : ℂ) (u : D) :
    fderiv ℝ (fun t => f t + q • g t) p u =
      fderiv ℝ f p u + q • fderiv ℝ g p u := by
  let J : V →L[ℝ] V := (q • ContinuousLinearMap.id ℂ V).restrictScalars ℝ
  have h : HasFDerivAt (fun t => q • g t) (J.comp (fderiv ℝ g p)) p :=
    J.hasFDerivAt.comp p hg.hasFDerivAt
  exact DFunLike.congr_fun (hf.hasFDerivAt.add h).fderiv u

end Differential

section Infinitesimal

variable {E V : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedSpace ℝ V]
  [IsScalarTower ℝ ℂ V]

private def verticalD (X : E × V → V) (p : E × V) (u : V) : V :=
  fderiv ℝ X p (0,u)

private def action (a : E) (X Y : E × V → V) (p : E × V) : V :=
  fderiv ℝ Y p (a,X p)

private def commutator (a b : E) (X Y : E × V → V) (p : E × V) : V :=
  action a X Y p - action b Y X p

private def mixed (a : E) (X Y : E × V → V) (p : E × V) (u : V) : V :=
  fderiv ℝ (fderiv ℝ Y) p (a,X p) (0,u)

private def LiftEquation (g : V → Two V) (p : E × V) (X : E × V → V) : Prop :=
  ContDiffAt ℝ ∞ X p ∧
  (∀ u : V, verticalD X p (I • u) = I • verticalD X p u) ∧
  ∀ u v : V, fderiv ℝ g p.2 (X p) u v + g p.2 (verticalD X p u) v +
    g p.2 u (verticalD X p v) = 0

variable {g : V → Two V} {p : E × V} {X Y : E × V → V}

omit [IsScalarTower ℝ ℂ V] in
private theorem sliceAut {s : E} {z : V} (h : LiftEquation g (s,z) X) :
    IsAutAt g z (fun w => X (s,w)) := by
  have df := (h.1.differentiableAt (by simp)).hasFDerivAt
  have d (u : V) : fderiv ℝ (fun w => X (s,w)) z u = verticalD X (s,z) u :=
    DFunLike.congr_fun
      (df.comp z (hasFDerivAt_prodMk_right (𝕜 := ℝ) s z)).fderiv u
  have he : ContDiffAt ℝ ∞ (fun w : V => (s,w)) z :=
    contDiffAt_const.prodMk contDiffAt_id
  refine ⟨h.1.comp z he, ?_, ?_⟩
  · intro u
    rw [d (I • u), d u]
    exact h.2.1 u
  · intro u v
    rw [d u, d v]
    exact h.2.2 u v

omit [NormedSpace ℂ V] [IsScalarTower ℝ ℂ V] in
private theorem actionSmooth (hx : ContDiffAt ℝ ∞ X p)
    (hy : ContDiffAt ℝ ∞ Y p) (a : E) : ContDiffAt ℝ ∞ (action a X Y) p := by
  have hd : ContDiffAt ℝ ∞ (fderiv ℝ Y) p := hy.fderiv_right (by simp)
  have he : ContDiffAt ℝ ∞ (fun t => (a,X t)) p := contDiffAt_const.prodMk hx
  exact hd.clm_apply he

omit [NormedSpace ℂ V] [IsScalarTower ℝ ℂ V] in
private theorem verticalAction (hx : ContDiffAt ℝ ∞ X p)
    (hy : ContDiffAt ℝ ∞ Y p) (a : E) (u : V) :
    verticalD (action a X Y) p u =
      mixed a X Y p u + verticalD Y p (verticalD X p u) := by
  have hd : ContDiffAt ℝ ∞ (fderiv ℝ Y) p := hy.fderiv_right (by simp)
  have he : ContDiffAt ℝ ∞ (fun t => (a,X t)) p := contDiffAt_const.prodMk hx
  have de : fderiv ℝ (fun t => (a,X t)) p (0,u) = (0,fderiv ℝ X p (0,u)) :=
    DFunLike.congr_fun
      ((hasFDerivAt_prodMk_right (𝕜 := ℝ) a (X p)).comp p
        (hx.differentiableAt (by simp)).hasFDerivAt).fderiv (0,u)
  have r := dEval (hd.differentiableAt (by simp)) (he.differentiableAt (by simp)) (0,u)
  rw [de, hy.isSymmSndFDerivAt (by simp) (0,u) (a,X p)] at r
  exact r

private theorem mixedComplex (hy : ∀ᶠ t in 𝓝 p, LiftEquation g t Y)
    (X : E × V → V) (a : E) (u : V) :
    mixed a X Y p (I • u) = I • mixed a X Y p u := by
  have hd : ContDiffAt ℝ ∞ (fderiv ℝ Y) p :=
    hy.self_of_nhds.1.fderiv_right (by simp)
  have hu : ContDiffAt ℝ ∞ (fun t => fderiv ℝ Y t (0,u)) p :=
    hd.clm_apply contDiffAt_const
  have e : (fun t => fderiv ℝ Y t (0,I • u)) =ᶠ[𝓝 p]
      (fun t => I • fderiv ℝ Y t (0,u)) :=
    hy.mono (fun t ht => ht.2.1 u)
  have ee : fderiv ℝ (fun t => fderiv ℝ Y t (0,I • u)) p =
      fderiv ℝ (fun t => I • fderiv ℝ Y t (0,u)) p := e.fderiv_eq
  have r := DFunLike.congr_fun ee (a,X p)
  rw [dFixed (hd.differentiableAt (by simp)) (0,I • u),
    dScale (hu.differentiableAt (by simp)) I,
    dFixed (hd.differentiableAt (by simp)) (0,u)] at r
  exact r

/-- Differentiate the infinitesimal metric equation along a second lift. -/
private theorem differentiatedForm (hg : ContDiffAt ℝ ∞ g p.2)
    (hy : ∀ᶠ t in 𝓝 p, LiftEquation g t Y)
    (X : E × V → V) (a : E) (u v : V) :
    fderiv ℝ (fderiv ℝ g) p.2 (X p) (Y p) u v +
      fderiv ℝ g p.2 (action a X Y p) u v +
      (fderiv ℝ g p.2 (X p) (verticalD Y p u) v + g p.2 (mixed a X Y p u) v) +
      (fderiv ℝ g p.2 (X p) u (verticalD Y p v) + g p.2 u (mixed a X Y p v)) = 0 := by
  let G : E × V → Two V := fun t => g t.2
  let H : E × V → V →L[ℝ] Two V := fun t => fderiv ℝ g t.2
  let K (w : V) (t : E × V) := fderiv ℝ Y t (0,w)
  let d : E × V := (a,X p)
  have sy := hy.self_of_nhds.1
  have dy : ContDiffAt ℝ ∞ (fderiv ℝ Y) p := sy.fderiv_right (by simp)
  have dg : ContDiffAt ℝ ∞ (fderiv ℝ g) p.2 := hg.fderiv_right (by simp)
  have sG : ContDiffAt ℝ ∞ G p := hg.comp p contDiffAt_snd
  have sH : ContDiffAt ℝ ∞ H p := dg.comp p contDiffAt_snd
  have sK (w : V) : ContDiffAt ℝ ∞ (K w) p := dy.clm_apply contDiffAt_const
  have s₁ : ContDiffAt ℝ ∞ (fun t => H t (Y t)) p := sH.clm_apply sy
  have s₂ : ContDiffAt ℝ ∞ (fun t => H t (Y t) u) p := s₁.clm_apply contDiffAt_const
  have s₃ : ContDiffAt ℝ ∞ (fun t => H t (Y t) u v) p := s₂.clm_apply contDiffAt_const
  have s₄ : ContDiffAt ℝ ∞ (fun t => G t (K u t)) p := sG.clm_apply (sK u)
  have s₅ : ContDiffAt ℝ ∞ (fun t => G t (K u t) v) p := s₄.clm_apply contDiffAt_const
  have s₆ : ContDiffAt ℝ ∞ (fun t => G t u) p := sG.clm_apply contDiffAt_const
  have s₇ : ContDiffAt ℝ ∞ (fun t => G t u (K v t)) p := s₆.clm_apply (sK v)
  have he : (fun t => H t (Y t) u v + G t (K u t) v + G t u (K v t)) =ᶠ[𝓝 p]
      (fun _ => (0 : ℝ)) := hy.mono (fun t ht => ht.2.2 u v)
  have hd : fderiv ℝ (fun t => H t (Y t) u v + G t (K u t) v + G t u (K v t)) p d = 0 := by
    have hder : fderiv ℝ (fun t => H t (Y t) u v + G t (K u t) v + G t u (K v t)) p =
        fderiv ℝ (fun _ : E × V => (0 : ℝ)) p := he.fderiv_eq
    rw [hder]
    simp
  have eG : fderiv ℝ G p d = fderiv ℝ g p.2 (X p) :=
    dSnd p (hg.differentiableAt (by simp)) d
  have eH : fderiv ℝ H p d = fderiv ℝ (fderiv ℝ g) p.2 (X p) :=
    dSnd p (dg.differentiableAt (by simp)) d
  have eK (w : V) : fderiv ℝ (K w) p d = mixed a X Y p w :=
    dFixed (dy.differentiableAt (by simp)) (0,w) d
  rw [dPlus ((s₃.add s₅).differentiableAt (by simp)) (s₇.differentiableAt (by simp)) d,
    dPlus (s₃.differentiableAt (by simp)) (s₅.differentiableAt (by simp)) d,
    dFixed (s₂.differentiableAt (by simp)) v d,
    dFixed (s₁.differentiableAt (by simp)) u d,
    dEval (sH.differentiableAt (by simp)) (sy.differentiableAt (by simp)) d,
    dFixed (s₄.differentiableAt (by simp)) v d,
    dEval (sG.differentiableAt (by simp)) ((sK u).differentiableAt (by simp)) d,
    dEval (s₆.differentiableAt (by simp)) ((sK v).differentiableAt (by simp)) d,
    dFixed (sG.differentiableAt (by simp)) u d, eG, eH, eK u, eK v] at hd
  simp only [ContinuousLinearMap.add_apply] at hd
  exact hd

/-- The commutator of two real Kähler lifts with constant base parts is
vertical and is an infinitesimal holomorphic isometry on each fiber. -/
private theorem commutatorEquation (hg : ContDiffAt ℝ ∞ g p.2)
    (hX : ∀ᶠ t in 𝓝 p, LiftEquation g t X)
    (hY : ∀ᶠ t in 𝓝 p, LiftEquation g t Y) (a b : E) :
    LiftEquation g p (commutator a b X Y) := by
  have hx := hX.self_of_nhds
  have hy := hY.self_of_nhds
  have ha := actionSmooth hx.1 hy.1 a
  have hb := actionSmooth hy.1 hx.1 b
  have dv (u : V) : verticalD (commutator a b X Y) p u =
      mixed a X Y p u + verticalD Y p (verticalD X p u) -
      (mixed b Y X p u + verticalD X p (verticalD Y p u)) := by
    have e := dMinus (ha.differentiableAt (by simp)) (hb.differentiableAt (by simp)) (0,u)
    exact e.trans (congrArg₂ (fun x y : V => x - y)
      (verticalAction hx.1 hy.1 a u) (verticalAction hy.1 hx.1 b u))
  refine ⟨ha.sub hb, ?_, ?_⟩
  · intro u
    simp only [dv, mixedComplex hY X a, mixedComplex hX Y b,
      hx.2.1, hy.2.1, smul_sub, smul_add]
  · intro u v
    have e₁ := differentiatedForm hg hY X a u v
    have e₂ := differentiatedForm hg hX Y b u v
    rw [hg.isSymmSndFDerivAt (by simp) (Y p) (X p)] at e₂
    change fderiv ℝ g p.2 (action a X Y p - action b Y X p) u v +
      g p.2 (verticalD (commutator a b X Y) p u) v +
      g p.2 u (verticalD (commutator a b X Y) p v) = 0
    rw [dv u, dv v]
    simp only [map_add, map_sub, ContinuousLinearMap.add_apply,
      ContinuousLinearMap.sub_apply]
    linear_combination e₁ - e₂ - (hx.2.2 (verticalD Y p u) v) -
      (hx.2.2 u (verticalD Y p v)) + (hy.2.2 (verticalD X p u) v) +
      (hy.2.2 u (verticalD X p v))

/-- Chain rule for the vertical component of a lifted derivative under
a change of fiber coordinates. The Hessian terms cancel in the bracket. -/
private theorem actionChange {T : V → V} {s : E} {z : V}
    {X' Y' : E × V → V} (ht : ContDiffAt ℝ ∞ T z)
    (hy : ContDiffAt ℝ ∞ Y (s,z)) (hy' : ContDiffAt ℝ ∞ Y' (s,T z))
    (ex : X' (s,T z) = fderiv ℝ T z (X (s,z)))
    (ey : (fun t : E × V => Y' (t.1,T t.2)) =ᶠ[𝓝 (s,z)]
      (fun t => fderiv ℝ T t.2 (Y t))) (a : E) :
    action a X' Y' (s,T z) =
      fderiv ℝ (fderiv ℝ T) z (X (s,z)) (Y (s,z)) +
      fderiv ℝ T z (action a X Y (s,z)) := by
  have h₁ : HasFDerivAt (fun t : E × V => t.1) (ContinuousLinearMap.fst ℝ E V) (s,z) :=
    (ContinuousLinearMap.fst ℝ E V).hasFDerivAt
  have h₂ : HasFDerivAt (fun t : E × V => T t.2)
      ((fderiv ℝ T z).comp (ContinuousLinearMap.snd ℝ E V)) (s,z) :=
    (ht.differentiableAt (by simp)).hasFDerivAt.comp (s,z)
      (ContinuousLinearMap.snd ℝ E V).hasFDerivAt
  have h₃ : HasFDerivAt Y' (fderiv ℝ Y' (s,T z))
      ((fun t : E × V => (t.1,T t.2)) (s,z)) :=
    (hy'.differentiableAt (by simp)).hasFDerivAt
  have dt : ContDiffAt ℝ ∞ (fderiv ℝ T) z := ht.fderiv_right (by simp)
  have dt' : ContDiffAt ℝ ∞ (fun t : E × V => fderiv ℝ T t.2) (s,z) :=
    dt.comp (s,z) contDiffAt_snd
  have de : fderiv ℝ (fun t : E × V => fderiv ℝ T t.2) (s,z) (a,X (s,z)) =
      fderiv ℝ (fderiv ℝ T) z (X (s,z)) :=
    dSnd (s,z) (dt.differentiableAt (by simp)) (a,X (s,z))
  have ee : fderiv ℝ (fun t : E × V => Y' (t.1,T t.2)) (s,z) =
      fderiv ℝ (fun t : E × V => fderiv ℝ T t.2 (Y t)) (s,z) := ey.fderiv_eq
  unfold action
  rw [ex]
  calc
    _ = fderiv ℝ (fun t : E × V => Y' (t.1,T t.2)) (s,z) (a,X (s,z)) :=
      (DFunLike.congr_fun (h₃.comp (s,z) (h₁.prodMk h₂)).fderiv (a,X (s,z))).symm
    _ = _ := by
      rw [ee, dEval (dt'.differentiableAt (by simp)) (hy.differentiableAt (by simp)), de]

private theorem commutatorChange {T : V → V} {s : E} {z : V}
    {X' Y' : E × V → V} (ht : ContDiffAt ℝ ∞ T z)
    (hx : ContDiffAt ℝ ∞ X (s,z)) (hy : ContDiffAt ℝ ∞ Y (s,z))
    (hx' : ContDiffAt ℝ ∞ X' (s,T z)) (hy' : ContDiffAt ℝ ∞ Y' (s,T z))
    (ex : (fun t : E × V => X' (t.1,T t.2)) =ᶠ[𝓝 (s,z)]
      (fun t => fderiv ℝ T t.2 (X t)))
    (ey : (fun t : E × V => Y' (t.1,T t.2)) =ᶠ[𝓝 (s,z)]
      (fun t => fderiv ℝ T t.2 (Y t))) (a b : E) :
    commutator a b X' Y' (s,T z) = fderiv ℝ T z (commutator a b X Y (s,z)) := by
  unfold commutator
  rw [actionChange ht hy hy' ex.eq_of_nhds ey a,
    actionChange ht hx hx' ey.eq_of_nhds ex b,
    ht.isSymmSndFDerivAt (by simp) (X (s,z)) (Y (s,z)), map_sub]
  abel

end Infinitesimal

abbrev Fields (n : ℕ) (Y : Type*) := Y → Vec n → Vec n
abbrev Family (m n : ℕ) (Y : Type*) := Vec m → Fields n Y
abbrev Columns (m n : ℕ) (Y : Type*) := Fin m → Family m n Y
abbrev Table (m n : ℕ) (Y : Type*) := Fin m → Fin m → Family m n Y
abbrev Forms (n : ℕ) (Y : Type*) := Y → Vec n → Two (Vec n)
abbrev Connection (m n : ℕ) (Y : Type*) := Vec m → Vec m →ₗ[ℝ] Fields n Y
abbrev BarOperator (m n : ℕ) (Y : Type*) := Vec m → Vec m →ₗ⋆[ℂ] Fields n Y

def patch (n : ℕ) {Y : Type*} [TopologicalSpace Y] [ChartedSpace (Vec n) Y]
    (c : Y) : Set (Vec n) := (chartAt (Vec n) c).target

def overlap (n : ℕ) {Y : Type*} [TopologicalSpace Y] [ChartedSpace (Vec n) Y]
    (c d : Y) : Set (Vec n) :=
  ((chartAt (Vec n) c).symm.trans (chartAt (Vec n) d)).source

def transition (n : ℕ) {Y : Type*} [TopologicalSpace Y] [ChartedSpace (Vec n) Y]
    (c d : Y) (z : Vec n) : Vec n :=
  chartAt (Vec n) d ((chartAt (Vec n) c).symm z)

variable {m n : ℕ} {Y : Type*} [TopologicalSpace Y] [ChartedSpace (Vec n) Y]

/-- The chart description of the complex model and its real Kähler form.
The cyclic differential identity is the coordinate expression for dω = 0. -/
def KahlerModel (g : Forms n Y) : Prop :=
  (∀ c d : Y, ∀ z ∈ overlap n c d,
    ContDiffAt ℝ ∞ (transition n c d) z ∧
    DifferentiableAt ℂ (transition n c d) z ∧
    ∀ u v : Vec n, g d (transition n c d z)
      (fderiv ℝ (transition n c d) z u) (fderiv ℝ (transition n c d) z v) = g c z u v) ∧
  ∀ c : Y, ∀ z ∈ patch n c, ContDiffAt ℝ ∞ (g c) z ∧
    (∀ u v : Vec n, g c z u v = -g c z v u) ∧
    (∀ u v : Vec n, g c z (I • u) (I • v) = g c z u v) ∧
    (∀ u : Vec n, u ≠ 0 → 0 < g c z u (I • u)) ∧
    ∀ u v w : Vec n, fderiv ℝ (g c) z u v w + fderiv ℝ (g c) z v w u +
      fderiv ℝ (g c) z w u v = 0

/-- Coherent chart coefficients of a tangent field. -/
def Coherent (A : Fields n Y) : Prop :=
  (∀ c : Y, ∀ z, z ∉ patch n c → A c z = 0) ∧
  ∀ c d : Y, ∀ z ∈ overlap n c d,
    A d (transition n c d z) = fderiv ℝ (transition n c d) z (A c z)

def Killing (g : Forms n Y) (A : Fields n Y) : Prop :=
  Coherent A ∧ ∀ c : Y, ∀ z ∈ patch n c, IsAutAt (g c) z (A c)

private theorem killingZero (g : Forms n Y) : Killing g 0 := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro c z hz
    rfl
  · intro c d z hz
    change (0 : Vec n) = fderiv ℝ (transition n c d) z 0
    rw [map_zero]
  · intro c z hz
    change IsAutAt (g c) z (fun _ => 0)
    refine ⟨contDiffAt_const, ?_, ?_⟩ <;> intros <;> simp

private theorem killingAdd {g : Forms n Y} {A B : Fields n Y}
    (ha : Killing g A) (hb : Killing g B) : Killing g (A + B) := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro c z hz
    change A c z + B c z = 0
    rw [ha.1.1 c z hz, hb.1.1 c z hz, add_zero]
  · intro c d z hz
    change A d (transition n c d z) + B d (transition n c d z) =
      fderiv ℝ (transition n c d) z (A c z + B c z)
    rw [ha.1.2 c d z hz, hb.1.2 c d z hz, map_add]
  · intro c z hz
    have a := ha.2 c z hz
    have b := hb.2 c z hz
    have da := a.1.differentiableAt (by simp)
    have db := b.1.differentiableAt (by simp)
    change IsAutAt (g c) z (fun t => A c t + B c t)
    refine ⟨a.1.add b.1, ?_, ?_⟩
    · intro u
      rw [dPlus da db (I • u), dPlus da db u, a.2.1 u, b.2.1 u, smul_add]
    · intro u v
      simp only [dPlus da db, map_add, ContinuousLinearMap.add_apply]
      linear_combination (a.2.2 u v) + (b.2.2 u v)

private theorem killingScale {g : Forms n Y} {A : Fields n Y}
    (r : ℝ) (ha : Killing g A) : Killing g (r • A) := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro c z hz
    change r • A c z = 0
    rw [ha.1.1 c z hz, smul_zero]
  · intro c d z hz
    change r • A d (transition n c d z) = fderiv ℝ (transition n c d) z (r • A c z)
    rw [ha.1.2 c d z hz, map_smul]
  · intro c z hz
    have a := ha.2 c z hz
    let L : Vec n →L[ℝ] Vec n := r • ContinuousLinearMap.id ℝ (Vec n)
    have d (u : Vec n) : fderiv ℝ (fun w => r • A c w) z u =
        r • fderiv ℝ (A c) z u :=
      DFunLike.congr_fun
        (L.hasFDerivAt.comp z (a.1.differentiableAt (by simp)).hasFDerivAt).fderiv u
    change IsAutAt (g c) z (fun w => r • A c w)
    have hL : ContDiffAt ℝ ∞ (fun _ : Vec n => L) z := contDiffAt_const
    have hs := hL.clm_apply a.1
    refine ⟨hs, ?_, ?_⟩
    · intro u
      rw [d (I • u), d u, a.2.1 u, smul_comm r I]
    · intro u v
      simp only [d, map_smul, ContinuousLinearMap.smul_apply]
      rw [← smul_add, ← smul_add, a.2.2 u v, smul_zero]

/-- The real Lie algebra aut(Y,ω), in the chart representation of fields. -/
def aut (g : Forms n Y) : Submodule ℝ (Fields n Y) where
  carrier := {A | Killing g A}
  zero_mem' := killingZero g
  add_mem' := by
    intro A B ha hb
    exact killingAdd ha hb
  smul_mem' := by
    intro r A ha
    exact killingScale r ha

def raw (A : Family m n Y) (c : Y) (p : Vec m × Vec n) : Vec n := A p.1 c p.2

/-- In a unitary frame the vertical form is independent of the base.
The equation here is the project's Kähler horizontal-lift equation. -/
def KahlerOn (U : Set (Vec m)) (g : Forms n Y) (L : Connection m n Y) : Prop :=
  (∀ s ∈ U, ∀ b : Vec m, Coherent (L s b)) ∧
  ∀ s ∈ U, ∀ c : Y, ∀ z ∈ patch n c,
    IsKahlerLiftAt (fun p : Vec m × Vec n => g c p.2) (s,z)
      (fun b p => L p.1 b c p.2)

private def Regular (U : Set (Vec m)) (g : Forms n Y) (A : Family m n Y) : Prop :=
  (∀ s ∈ U, Coherent (A s)) ∧
  ∀ s ∈ U, ∀ c : Y, ∀ z ∈ patch n c, LiftEquation (g c) (s,z) (raw A c)

variable {U : Set (Vec m)} {g : Forms n Y} {L : Connection m n Y}
  {A B C D : Family m n Y} {s : Vec m}

private theorem regularOfLift (hg : KahlerModel g) (hl : KahlerOn U g L) (a : Vec m) :
    Regular U g (fun t => L t a) := by
  refine ⟨fun t ht => hl.1 t ht a, ?_⟩
  intro t ht c z hz
  let K : Vec m → Vec m × Vec n → Vec n := fun b p => L p.1 b c p.2
  have h := hl.2 t ht c z hz a
  have hs : ContDiffAt ℝ ∞ (K a) (t,z) := h.1
  change LiftEquation (g c) (t,z) (K a)
  refine ⟨hs, ?_, ?_⟩
  · intro u
    have hr := (hs.differentiableAt (by simp)).hasFDerivAt.comp z
      (hasFDerivAt_prodMk_right (𝕜 := ℝ) t z)
    have hc : DifferentiableAt ℂ (fun w : Vec n => K a (t,w)) z := h.2.1
    have e := hr.unique (hc.hasFDerivAt.restrictScalars ℝ)
    have r (w : Vec n) : verticalD (K a) (t,z) w =
        fderiv ℂ (fun q => K a (t,q)) z w := DFunLike.congr_fun e w
    rw [r (I • u), r u, map_smul]
  · intro u v
    have eg : fderiv ℝ (fun p : Vec m × Vec n => g c p.2) (t,z) (a,K a (t,z)) =
        fderiv ℝ (g c) z (K a (t,z)) :=
      dSnd (t,z) ((hg.2 c z hz).1.differentiableAt (by simp)) (a,K a (t,z))
    rw [← eg]
    exact h.2.2 u v

private theorem pairNear {R T : Type*} [TopologicalSpace R] [TopologicalSpace T]
    {x : R} {y : T} {P : Set R} {Q : Set T} (hp : P ∈ 𝓝 x) (hq : Q ∈ 𝓝 y) :
    ∀ᶠ p in 𝓝 (x,y), p.1 ∈ P ∧ p.2 ∈ Q :=
  ((continuous_fst.tendsto (x,y)).eventually (show ∀ᶠ t in 𝓝 x, t ∈ P from hp)).and
    ((continuous_snd.tendsto (x,y)).eventually (show ∀ᶠ t in 𝓝 y, t ∈ Q from hq))

private theorem regularNear (hu : IsOpen U) (ha : Regular U g A) (hs : s ∈ U)
    {c : Y} {z : Vec n} (hz : z ∈ patch n c) :
    ∀ᶠ p in 𝓝 (s,z), LiftEquation (g c) p (raw A c) :=
  (pairNear (hu.mem_nhds hs) ((chartAt (Vec n) c).open_target.mem_nhds hz)).mono
    (fun p hp => ha.2 p.1 hp.1 c p.2 hp.2)

private theorem transitionNear (hu : IsOpen U) (ha : Regular U g A) (hs : s ∈ U)
    {c d : Y} {z : Vec n} (hz : z ∈ overlap n c d) :
    (fun p : Vec m × Vec n => raw A d (p.1,transition n c d p.2)) =ᶠ[𝓝 (s,z)]
      (fun p => fderiv ℝ (transition n c d) p.2 (raw A c p)) := by
  have h := ((chartAt (Vec n) c).symm.trans (chartAt (Vec n) d)).open_source
  exact (pairNear (hu.mem_nhds hs) (h.mem_nhds hz)).mono
    (fun p hp => (ha.1 p.1 hp.1).2 c d p.2 hp.2)

/-- Real base derivative and fiber directional derivative in a fixed frame. -/
def baseD (a : Vec m) (A : Family m n Y) (s : Vec m) : Fields n Y :=
  fun c z => fderiv ℝ (fun t => A t c z) s a

def fibreD (X Z : Fields n Y) : Fields n Y :=
  fun c z => fderiv ℝ (Z c) z (X c z)

def along (a : Vec m) (A B : Family m n Y) (s : Vec m) : Fields n Y :=
  baseD a B s + fibreD (A s) (B s)

def realCurvature (a b : Vec m) (A B : Family m n Y) (s : Vec m) : Fields n Y :=
  along a A B s - along b B A s

private theorem offPatch (hu : IsOpen U) (ha : Regular U g A) (hs : s ∈ U)
    {c : Y} {z : Vec n} (hz : z ∉ patch n c) :
    (fun t => A t c z) =ᶠ[𝓝 s] (fun _ => 0) :=
  (show ∀ᶠ t in 𝓝 s, t ∈ U from hu.mem_nhds hs).mono
    (fun t ht => (ha.1 t ht).1 c z hz)

private theorem baseDiff (hu : IsOpen U) (ha : Regular U g A) (hs : s ∈ U)
    (c : Y) (z : Vec n) : DifferentiableAt ℝ (fun t => A t c z) s := by
  by_cases hz : z ∈ patch n c
  · have h := (ha.2 s hs c z hz).1
    exact ((h.differentiableAt (by simp)).hasFDerivAt.comp s
      (hasFDerivAt_prodMk_left (𝕜 := ℝ) s z)).differentiableAt
  · have h : ContDiffAt ℝ ∞ (fun _ : Vec m => (0 : Vec n)) s := contDiffAt_const
    exact (h.congr_of_eventuallyEq (offPatch hu ha hs hz)).differentiableAt (by simp)

private theorem baseOff (hu : IsOpen U) (ha : Regular U g A) (hs : s ∈ U)
    {c : Y} {z : Vec n} (hz : z ∉ patch n c) (a : Vec m) : baseD a A s c z = 0 := by
  have e : fderiv ℝ (fun t => A t c z) s =
      fderiv ℝ (fun _ : Vec m => (0 : Vec n)) s := (offPatch hu ha hs hz).fderiv_eq
  unfold baseD
  rw [e]
  simp

private theorem alongChart (A : Family m n Y) {c : Y} {z : Vec n}
    (hb : ContDiffAt ℝ ∞ (raw B c) (s,z)) (a : Vec m) :
    along a A B s c z = action a (raw A c) (raw B c) (s,z) := by
  have df := (hb.differentiableAt (by simp)).hasFDerivAt
  have ds := df.comp s (hasFDerivAt_prodMk_left (𝕜 := ℝ) s z)
  have dz := df.comp z (hasFDerivAt_prodMk_right (𝕜 := ℝ) s z)
  have es := DFunLike.congr_fun ds.fderiv a
  have ez := DFunLike.congr_fun dz.fderiv (A s c z)
  have e₁ : fderiv ℝ (fun t => B t c z) s a = fderiv ℝ (raw B c) (s,z) (a,0) := es
  have e₂ : fderiv ℝ (B s c) z (A s c z) =
      fderiv ℝ (raw B c) (s,z) (0,A s c z) := ez
  change fderiv ℝ (fun t => B t c z) s a + fderiv ℝ (B s c) z (A s c z) =
    fderiv ℝ (raw B c) (s,z) (a,A s c z)
  rw [e₁, e₂, ← map_add]
  simp

private theorem realChart (ha : Regular U g A) (hb : Regular U g B) (hs : s ∈ U)
    {c : Y} {z : Vec n} (hz : z ∈ patch n c) (a b : Vec m) :
    realCurvature a b A B s c z = commutator a b (raw A c) (raw B c) (s,z) :=
  congrArg₂ (fun x y : Vec n => x - y)
    (alongChart A (hb.2 s hs c z hz).1 a) (alongChart B (ha.2 s hs c z hz).1 b)

private theorem realAut (hg : KahlerModel g) (hu : IsOpen U)
    (ha : Regular U g A) (hb : Regular U g B) (hs : s ∈ U) (a b : Vec m) :
    realCurvature a b A B s ∈ aut g := by
  change Killing g (realCurvature a b A B s)
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro c z hz
    change baseD a B s c z + fderiv ℝ (B s c) z (A s c z) -
      (baseD b A s c z + fderiv ℝ (A s c) z (B s c z)) = 0
    rw [baseOff hu hb hs hz a, baseOff hu ha hs hz b,
      (ha.1 s hs).1 c z hz, (hb.1 s hs).1 c z hz]
    simp
  · intro c d z hz
    have hcd : z ∈ patch n c ∧ (chartAt (Vec n) c).symm z ∈ (chartAt (Vec n) d).source := hz
    have hd : transition n c d z ∈ patch n d := (chartAt (Vec n) d).map_source hcd.2
    rw [realChart ha hb hs hd a b, realChart ha hb hs hcd.1 a b]
    exact commutatorChange (hg.1 c d z hz).1
      (ha.2 s hs c z hcd.1).1 (hb.2 s hs c z hcd.1).1
      (ha.2 s hs d _ hd).1 (hb.2 s hs d _ hd).1
      (transitionNear hu ha hs hz) (transitionNear hu hb hs hz) a b
  · intro c z hz
    have e : realCurvature a b A B s c =ᶠ[𝓝 z]
        (fun w => commutator a b (raw A c) (raw B c) (s,w)) :=
      (show ∀ᶠ w in 𝓝 z, w ∈ patch n c from
        (chartAt (Vec n) c).open_target.mem_nhds hz).mono
          (fun w hw => realChart ha hb hs hw a b)
    have h := sliceAut (commutatorEquation (hg.2 c z hz).1
      (regularNear hu ha hs hz) (regularNear hu hb hs hz) a b)
    have de : fderiv ℝ (realCurvature a b A B s c) z =
        fderiv ℝ (fun w => commutator a b (raw A c) (raw B c) (s,w)) z := e.fderiv_eq
    refine ⟨h.1.congr_of_eventuallyEq e, ?_, ?_⟩
    · intro u
      rw [de]
      exact h.2.1 u
    · intro u v
      rw [de, e.eq_of_nhds]
      exact h.2.2 u v

/- The two Wirtinger derivatives use the real half-coordinate vectors.
The second term in qStep is the signed imaginary base derivative and the
last term differentiates in the actual vertical direction of the lift. -/

def ex (i : Fin m) : Vec m := (2 : ℝ)⁻¹ • axis i
def ey (i : Fin m) : Vec m := I • ex i

def vx (L : Connection m n Y) (i : Fin m) : Family m n Y := fun t => L t (ex i)
def vy (L : Connection m n Y) (i : Fin m) : Family m n Y := fun t => L t (ey i)

def mix (q : ℂ) (A B : Family m n Y) (t : Vec m) : Fields n Y := A t + q • B t

def signed (L : Connection m n Y) (q : ℂ) (i : Fin m) : Family m n Y :=
  mix q (vx L i) (vy L i)

def barred (F : BarOperator m n Y) (i : Fin m) (t : Vec m) : Fields n Y := F t (axis i)

/-- Purity identifies the prescribed barred quotient lift with the
antilinear part of the underlying real connection. -/
def PureBar (U : Set (Vec m)) (L : Connection m n Y) (F : BarOperator m n Y) : Prop :=
  ∀ t ∈ U, ∀ b : Vec m, F t b = L t ((2 : ℝ)⁻¹ • b) +
    I • L t (I • ((2 : ℝ)⁻¹ • b))

def qStep (q : ℂ) (a b : Vec m) (A B : Family m n Y) (t : Vec m) : Fields n Y :=
  baseD a B t + q • baseD b B t + fibreD (A t) (B t)

/-- Vertical coefficient of the bracket of two coordinate quotient lifts.
For q = -I this is F^{2,0}, and for q = I it is F^{0,2}. -/
def curvature (q : ℂ) (Z : Columns m n Y) (i j : Fin m) (t : Vec m) : Fields n Y :=
  qStep q (ex i) (ey i) (Z i) (Z j) t - qStep q (ex j) (ey j) (Z j) (Z i) t

def partP (L : Connection m n Y) (i j : Fin m) (t : Vec m) : Fields n Y :=
  realCurvature (ex i) (ex j) (vx L i) (vx L j) t -
  realCurvature (ey i) (ey j) (vy L i) (vy L j) t

def partQ (L : Connection m n Y) (i j : Fin m) (t : Vec m) : Fields n Y :=
  realCurvature (ey i) (ex j) (vy L i) (vx L j) t +
  realCurvature (ex i) (ey j) (vx L i) (vy L j) t

private theorem baseMix (hu : IsOpen U) (ha : Regular U g A) (hb : Regular U g B)
    (hs : s ∈ U) (a : Vec m) (q : ℂ) :
    baseD a (mix q A B) s = baseD a A s + q • baseD a B s := by
  funext c z
  exact dMix (baseDiff hu ha hs c z) (baseDiff hu hb hs c z) q a

private theorem complexDirection {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedSpace ℝ V]
    [IsScalarTower ℝ ℂ V] {f : V → V} {w : V} {k : V → Two V}
    (h : IsAutAt k w f) {q : ℂ} (hq : q = -I ∨ q = I) (u : V) :
    fderiv ℝ f w (q • u) = q • fderiv ℝ f w u := by
  rcases hq with rfl | rfl
  · rw [neg_smul, map_neg, h.2.1 u, neg_smul]
  · exact h.2.1 u

private theorem fibreMix (ha : Regular U g A) (hb : Regular U g B)
    (hc : Regular U g C) (hd : Regular U g D) (hs : s ∈ U)
    {q : ℂ} (hq : q = -I ∨ q = I) :
    fibreD (mix q A B s) (mix q C D s) =
      fibreD (A s) (C s) + q • fibreD (B s) (C s) +
        q • (fibreD (A s) (D s) + q • fibreD (B s) (D s)) := by
  funext c z
  change fderiv ℝ (fun w => C s c w + q • D s c w) z (A s c z + q • B s c z) =
    fderiv ℝ (C s c) z (A s c z) + q • fderiv ℝ (C s c) z (B s c z) +
      q • (fderiv ℝ (D s c) z (A s c z) + q • fderiv ℝ (D s c) z (B s c z))
  by_cases hz : z ∈ patch n c
  · have h₁ : IsAutAt (g c) z (C s c) := sliceAut (hc.2 s hs c z hz)
    have h₂ : IsAutAt (g c) z (D s c) := sliceAut (hd.2 s hs c z hz)
    rw [dMix (h₁.1.differentiableAt (by simp)) (h₂.1.differentiableAt (by simp)) q,
      map_add, map_add, complexDirection h₁ hq, complexDirection h₂ hq]
  · rw [(ha.1 s hs).1 c z hz, (hb.1 s hs).1 c z hz]
    simp

private theorem qExpand (hu : IsOpen U) (ha : Regular U g A) (hb : Regular U g B)
    (hc : Regular U g C) (hd : Regular U g D) (hs : s ∈ U)
    {q : ℂ} (hq : q = -I ∨ q = I) (a b : Vec m) :
    qStep q a b (mix q A B) (mix q C D) s =
      along a A C s - along b B D s + q • (along b B C s + along a A D s) := by
  have hqq : q * q = -1 := by
    rcases hq with rfl | rfl <;> simp [Complex.I_mul_I]
  unfold qStep
  rw [baseMix hu hc hd hs a q, baseMix hu hc hd hs b q, fibreMix ha hb hc hd hs hq]
  unfold along
  simp only [smul_add, ← mul_smul, hqq, neg_one_smul]
  abel

private theorem signedIdentity (hg : KahlerModel g) (hu : IsOpen U)
    (hl : KahlerOn U g L) (hs : s ∈ U) {q : ℂ} (hq : q = -I ∨ q = I)
    (i j : Fin m) :
    curvature q (signed L q) i j s = partP L i j s + q • partQ L i j s := by
  have hx (k : Fin m) : Regular U g (vx L k) := regularOfLift hg hl (ex k)
  have hy (k : Fin m) : Regular U g (vy L k) := regularOfLift hg hl (ey k)
  unfold curvature signed
  rw [qExpand hu (hx i) (hy i) (hx j) (hy j) hs hq (ex i) (ey i),
    qExpand hu (hx j) (hy j) (hx i) (hy i) hs hq (ex j) (ey j)]
  unfold partP partQ realCurvature
  simp only [smul_add, smul_sub]
  abel

private theorem partsAut (hg : KahlerModel g) (hu : IsOpen U)
    (hl : KahlerOn U g L) (hs : s ∈ U) (i j : Fin m) :
    partP L i j s ∈ aut g ∧ partQ L i j s ∈ aut g := by
  have hx (k : Fin m) : Regular U g (vx L k) := regularOfLift hg hl (ex k)
  have hy (k : Fin m) : Regular U g (vy L k) := regularOfLift hg hl (ey k)
  exact ⟨(aut g).sub_mem (realAut hg hu (hx i) (hx j) hs (ex i) (ex j))
      (realAut hg hu (hy i) (hy j) hs (ey i) (ey j)),
    (aut g).add_mem (realAut hg hu (hy i) (hx j) hs (ey i) (ex j))
      (realAut hg hu (hx i) (hy j) hs (ex i) (ey j))⟩

private theorem barredIdentity {F : BarOperator m n Y} (hu : IsOpen U)
    (hp : PureBar U L F) (hs : s ∈ U) (i j : Fin m) :
    curvature I (barred F) i j s = curvature I (signed L I) i j s := by
  have he (k : Fin m) (t : Vec m) (ht : t ∈ U) : barred F k t = signed L I k t :=
    hp t ht (axis k)
  have de (k : Fin m) (a : Vec m) : baseD a (barred F k) s = baseD a (signed L I k) s := by
    funext c z
    have e : (fun t => barred F k t c z) =ᶠ[𝓝 s] (fun t => signed L I k t c z) :=
      (show ∀ᶠ t in 𝓝 s, t ∈ U from hu.mem_nhds hs).mono
        (fun t ht => congrArg (fun v : Fields n Y => v c z) (he k t ht))
    have hder : fderiv ℝ (fun t => barred F k t c z) s =
        fderiv ℝ (fun t => signed L I k t c z) s := e.fderiv_eq
    exact DFunLike.congr_fun hder a
  unfold curvature qStep
  rw [de j (ex i), de j (ey i), de i (ex j), de i (ey j), he i s hs, he j s hs]

/-- The span is formed in a common ambient real vector space of chart
coefficients. Its inclusion in aut supplies holomorphicity and coherence
of every element, so this computes the span in H⁰(Y,TY). -/
def coefficientSpan (P Q : Table m n Y) (t : Vec m) : Submodule ℝ (Fields n Y) :=
  Submodule.span ℝ {x | ∃ i j : Fin m, i < j ∧ (x = P i j t ∨ x = Q i j t)}

/-- Equivalently, the intersection of K and I K consists of zero. -/
abbrev TotallyReal (K : Submodule ℝ (Fields n Y)) : Prop :=
  ∀ x : K, I • x.val ∈ K → x = 0

private theorem spanLe {P Q : Table m n Y} {M : Submodule ℝ (Fields n Y)}
    (h : ∀ i j, P i j s ∈ M ∧ Q i j s ∈ M) : coefficientSpan P Q s ≤ M := by
  unfold coefficientSpan
  apply Submodule.span_le.mpr
  intro x hx
  rcases hx with ⟨i,j,_,e | e⟩
  · rw [e]
    exact (h i j).1
  · rw [e]
    exact (h i j).2

private theorem plusZero {M : Submodule ℝ (Fields n Y)} (h : TotallyReal M)
    {x y : Fields n Y} (hx : x ∈ M) (hy : y ∈ M) (e : x + I • y = 0) :
    x = 0 ∧ y = 0 := by
  have eq : ChernConnection.sumMap M (⟨x,hx⟩,⟨y,hy⟩) =
      ChernConnection.sumMap M (0,0) := by
    change x + I • y = (0 : Fields n Y) + I • (0 : Fields n Y)
    rw [e, smul_zero, add_zero]
  have r := ChernConnection.sumMap_injective M h eq
  exact ⟨congrArg (fun p : M × M => p.1.val) r,
    congrArg (fun p : M × M => p.2.val) r⟩

private theorem signsZero {M : Submodule ℝ (Fields n Y)} (h : TotallyReal M)
    {x y : Fields n Y} (hx : x ∈ M) (hy : y ∈ M) :
    x - I • y = 0 ↔ x + I • y = 0 := by
  constructor
  · intro e
    have r := plusZero h hx (M.neg_mem hy) (by rw [smul_neg, ← sub_eq_add_neg, e])
    have ry : y = 0 := by simpa using r.2
    rw [r.1, ry, smul_zero, add_zero]
  · intro e
    have r := plusZero h hx hy e
    rw [r.1, r.2, smul_zero, sub_zero]

private theorem ordered (q : ℂ) (Z : Columns m n Y) (t : Vec m) :
    (∀ i j, curvature q Z i j t = 0) ↔
      ∀ i j, i < j → curvature q Z i j t = 0 := by
  unfold curvature
  constructor
  · exact fun h i j _ => h i j
  · intro h i j
    rcases lt_trichotomy i j with hij | hij | hij
    · exact h i j hij
    · subst j
      exact sub_self _
    · exact sub_eq_zero.mpr (sub_eq_zero.mp (h j i hij)).symm

private theorem pointFlat (L : Connection m n Y) (F : BarOperator m n Y) (s : Vec m)
    (he : ∀ i j, curvature (-I) (signed L (-I)) i j s = partP L i j s - I • partQ L i j s ∧
      curvature I (barred F) i j s = partP L i j s + I • partQ L i j s)
    (hr : TotallyReal (coefficientSpan (partP L) (partQ L) s)) :
    (∀ i j, curvature (-I) (signed L (-I)) i j s = 0) ↔
      ∀ i j, curvature I (barred F) i j s = 0 := by
  have pair (i j : Fin m) (hij : i < j) :
      curvature (-I) (signed L (-I)) i j s = 0 ↔ curvature I (barred F) i j s = 0 := by
    rw [(he i j).1, (he i j).2]
    apply signsZero hr
    · unfold coefficientSpan
      apply Submodule.subset_span
      exact ⟨i,j,hij,Or.inl rfl⟩
    · unfold coefficientSpan
      apply Submodule.subset_span
      exact ⟨i,j,hij,Or.inr rfl⟩
  constructor
  · intro h
    apply (ordered I (barred F) s).mpr
    exact fun i j hij => (pair i j hij).mp (h i j)
  · intro h
    apply (ordered (-I) (signed L (-I)) s).mpr
    exact fun i j hij => (pair i j hij).mpr (h i j)

/- A presentation of a complex fiber bundle by full-fiber unitary
trivializations. The base coordinates and the fiber charts are allowed
to change independently. The real horizontal graph transforms by the
actual derivative of the product coordinate change. -/

structure Frame (m n : ℕ) (Y : Type*) [TopologicalSpace Y]
    {X S : Type*} [TopologicalSpace X] [TopologicalSpace S] (f : X → S) where
  base : OpenPartialHomeomorph S (Vec m)
  chart : OpenPartialHomeomorph X (Vec m × Y)
  domain_eq : chart.source = {x | f x ∈ base.source}
  image_eq : chart.target = {p | p.1 ∈ base.target}
  projection_eq : ∀ x ∈ chart.source, (chart x).1 = base (f x)
  hor : Connection m n Y
  bar : BarOperator m n Y

variable {X S ι : Type*} [TopologicalSpace X] [TopologicalSpace S] {f : X → S}

def baseChange (a b : Frame m n Y f) (t : Vec m) : Vec m := b.base (a.base.symm t)

def commonBase (a b : Frame m n Y f) (t : Vec m) : Prop :=
  t ∈ a.base.target ∧ a.base.symm t ∈ b.base.source

def changeY (a b : Frame m n Y f) (t : Vec m) (y : Y) : Y :=
  (b.chart (a.chart.symm (t,y))).2

def commonFiber (a b : Frame m n Y f) (c d : Y) (t : Vec m) (z : Vec n) : Prop :=
  z ∈ patch n c ∧ changeY a b t ((chartAt (Vec n) c).symm z) ∈ (chartAt (Vec n) d).source

def fiberChange (a b : Frame m n Y f) (c d : Y) (p : Vec m × Vec n) : Vec n :=
  chartAt (Vec n) d (changeY a b p.1 ((chartAt (Vec n) c).symm p.2))

def UnitaryChange (g : Forms n Y) (a b : Frame m n Y f) : Prop :=
  ∀ t : Vec m, commonBase a b t → ContDiffAt ℂ ∞ (baseChange a b) t ∧
    ∀ c d : Y, ∀ z : Vec n, commonFiber a b c d t z →
      ContDiffAt ℝ ∞ (fiberChange a b c d) (t,z) ∧
      DifferentiableAt ℂ (fun w => fiberChange a b c d (t,w)) z ∧
      (∀ u v : Vec n, g d (fiberChange a b c d (t,z))
        (fderiv ℝ (fiberChange a b c d) (t,z) (0,u))
        (fderiv ℝ (fiberChange a b c d) (t,z) (0,v)) = g c z u v) ∧
      ∀ u : Vec m, b.hor (baseChange a b t) (fderiv ℝ (baseChange a b) t u)
        d (fiberChange a b c d (t,z)) =
          fderiv ℝ (fiberChange a b c d) (t,z) (u,a.hor t u c z)

/-- The first projection of each product chart fixes the base part of
the lifts. The barred operator is given by its vertical antilinear part.
Purity and the transition equation identify it on overlapping frames. -/
def UnitaryAtlas (g : Forms n Y) (a : ι → Frame m n Y f) : Prop :=
  Function.Surjective f ∧
  (∀ s : S, ∃ k, s ∈ (a k).base.source) ∧
  (∀ k l, UnitaryChange g (a k) (a l)) ∧
  ∀ k, KahlerOn (a k).base.target g (a k).hor ∧
    PureBar (a k).base.target (a k).hor (a k).bar

/-- Vanishing is tested on every pair of coordinate vectors on a cover. -/
def Flat20 (a : ι → Frame m n Y f) : Prop :=
  ∀ k, ∀ t ∈ (a k).base.target, ∀ i j,
    curvature (-I) (signed (a k).hor (-I)) i j t = 0

def Flat02 (a : ι → Frame m n Y f) : Prop :=
  ∀ k, ∀ t ∈ (a k).base.target, ∀ i j,
    curvature I (barred (a k).bar) i j t = 0

/-- Proposition 4.14 in an arbitrary unitary atlas. The two curvature
coefficients are holomorphic Killing fields. If their real span is
totally real at each point, the two curvature tensors vanish together. -/
theorem kahlerCurvatures (g : Forms n Y) (hg : KahlerModel g)
    (a : ι → Frame m n Y f) (ha : UnitaryAtlas g a) :
    ∃ P Q : ι → Table m n Y,
      (∀ k i j, ∀ t ∈ (a k).base.target,
        P k i j t ∈ aut g ∧ Q k i j t ∈ aut g ∧
        curvature (-I) (signed (a k).hor (-I)) i j t = P k i j t - I • Q k i j t ∧
        curvature I (barred (a k).bar) i j t = P k i j t + I • Q k i j t) ∧
      (∀ k, ∀ t ∈ (a k).base.target, coefficientSpan (P k) (Q k) t ≤ aut g) ∧
      ((∀ k, ∀ t ∈ (a k).base.target, TotallyReal (coefficientSpan (P k) (Q k) t)) →
        (Flat20 a ↔ Flat02 a)) := by
  have hu (k : ι) : IsOpen (a k).base.target := (a k).base.open_target
  have hl (k : ι) := (ha.2.2.2 k).1
  have hp (k : ι) := (ha.2.2.2 k).2
  have hm (k : ι) (t : Vec m) (ht : t ∈ (a k).base.target) (i j : Fin m) :
      partP (a k).hor i j t ∈ aut g ∧ partQ (a k).hor i j t ∈ aut g :=
    partsAut hg (hu k) (hl k) ht i j
  have he (k : ι) (t : Vec m) (ht : t ∈ (a k).base.target) (i j : Fin m) :
      curvature (-I) (signed (a k).hor (-I)) i j t =
          partP (a k).hor i j t - I • partQ (a k).hor i j t ∧
      curvature I (barred (a k).bar) i j t =
          partP (a k).hor i j t + I • partQ (a k).hor i j t := by
    constructor
    · rw [signedIdentity hg (hu k) (hl k) ht (Or.inl rfl) i j,
        neg_smul, sub_eq_add_neg]
    · rw [barredIdentity (hu k) (hp k) ht i j]
      exact signedIdentity hg (hu k) (hl k) ht (Or.inr rfl) i j
  have flat (h : ∀ k, ∀ t ∈ (a k).base.target,
      TotallyReal (coefficientSpan (partP (a k).hor) (partQ (a k).hor) t)) :
      Flat20 a ↔ Flat02 a := by
    constructor
    · intro h20 k t ht
      exact (pointFlat (a k).hor (a k).bar t (he k t ht) (h k t ht)).mp (h20 k t ht)
    · intro h02 k t ht
      exact (pointFlat (a k).hor (a k).bar t (he k t ht) (h k t ht)).mpr (h02 k t ht)
  refine ⟨fun k => partP (a k).hor, fun k => partQ (a k).hor, ?_, ?_, flat⟩
  · intro k i j t ht
    exact ⟨(hm k t ht i j).1, (hm k t ht i j).2, he k t ht i j⟩
  · intro k t ht
    exact spanLe (hm k t ht)

/-- The manuscript case on complex manifolds. The general atlas lemma above
also works without the usual separation and countability conventions. -/
theorem kahlerCurvaturesOnManifolds
    [T2Space X] [SecondCountableTopology X] [T2Space S] [SecondCountableTopology S]
    [T2Space Y] [SecondCountableTopology Y] (g : Forms n Y) (hg : KahlerModel g)
    (a : ι → Frame m n Y f) (ha : UnitaryAtlas g a) :
    ∃ P Q : ι → Table m n Y,
      (∀ k i j, ∀ t ∈ (a k).base.target,
        P k i j t ∈ aut g ∧ Q k i j t ∈ aut g ∧
        curvature (-I) (signed (a k).hor (-I)) i j t = P k i j t - I • Q k i j t ∧
        curvature I (barred (a k).bar) i j t = P k i j t + I • Q k i j t) ∧
      (∀ k, ∀ t ∈ (a k).base.target, coefficientSpan (P k) (Q k) t ≤ aut g) ∧
      ((∀ k, ∀ t ∈ (a k).base.target, TotallyReal (coefficientSpan (P k) (Q k) t)) →
        (Flat20 a ↔ Flat02 a)) :=
  kahlerCurvatures g hg a ha

end NzLean.RelativelyKahlerFibrations.Proposition414

end
