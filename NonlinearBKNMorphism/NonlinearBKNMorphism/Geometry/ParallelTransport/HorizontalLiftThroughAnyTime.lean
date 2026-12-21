import NonlinearBKNMorphism.Geometry.ParallelTransport.ParallelTransportAlongPaths
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Convex.Basic
import Mathlib.Tactic.Ring

/-!
Li–Sheng, Connections, metrics and Higgs fields on complex fiber bundles,
§3.2, the remark on real connections, the horizontal ODE with both velocity
blocks, and the proof of Lemma 3.15.

We use the interval calculus and local ODE comparison of Definition310.
The total manifold here is real smooth. Its complex structure is required
only on the vertical tangent bundle. The real splitting used in the proof
is constructed from the complexified (1,0)-splitting.
-/

namespace NzLean.HolomorphicConnections

noncomputable section

open TopologicalSpace Filter Set
open Definition310
open scoped Manifold ContDiff Topology NNReal

universe u v

namespace RealBundleTransport

abbrev Coord (n : ℕ) := Fin n → ℂ

/-- This product is used as a real model for the total manifold. -/
abbrev TotalModel (n m : ℕ) := Coord n × Coord m

abbrev LiftMatrix (n m : ℕ) :=
  (Coord n × Coord n) →L[ℂ] TotalModel n m

/-- Actual real derivative of a change of charts. -/
def transitionD {Z : Type u} [TopologicalSpace Z]
    {F : Type v} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (e d : OpenPartialHomeomorph Z F) (x : Z) : F →L[ℝ] F :=
  fderiv ℝ (fun z => d (e.symm z)) (e x)

/-- The Nijenhuis tensor evaluated on constant vertical coordinate fields. -/
def verticalNijenhuis {n m : ℕ}
    (J : TotalModel n m → Coord m →L[ℝ] Coord m)
    (z : TotalModel n m) (a b : Coord m) : Coord m :=
  let D := fderiv ℝ J z
  D (0, J z a) b - D (0, J z b) a + J z (D (0, b) a - D (0, a) b)

/-- A smooth fiber bundle with an integrable vertical complex structure.
The product coordinates are the given local trivializations followed by
the base and fiber charts. Smoothness in both directions is tested against
the real manifold charts of X. The typical smooth fiber Y need not have
a fixed complex structure respected by the trivializations. -/
structure ComplexBundle (n m : ℕ) {X S : Type u} (Y : Type u)
    [TopologicalSpace X] [T2Space X] [ChartedSpace (TotalModel n m) X]
    [IsManifold 𝓘(ℝ,TotalModel n m) ∞ X]
    [TopologicalSpace S] [T2Space S] [ChartedSpace (Coord n) S]
    [IsManifold 𝓘(ℂ,Coord n) 1 S]
    [TopologicalSpace Y] [T2Space Y] [ChartedSpace (Coord m) Y]
    [IsManifold 𝓘(ℝ,Coord m) ∞ Y]
    (f : X → S) where
  onto : Function.Surjective f
  patch : S → Set S
  open_patch : ∀ s, IsOpen (patch s)
  mem_patch : ∀ s, s ∈ patch s
  patch_in : ∀ s, patch s ⊆ (chartAt (Coord n) s).source
  triv : S → OpenPartialHomeomorph X (S × Y)
  triv_source : ∀ s, (triv s).source = f ⁻¹' (patch s)
  triv_target : ∀ s, (triv s).target = patch s ×ˢ (Set.univ : Set Y)
  triv_proj : ∀ (s : S) (x : X), f x ∈ patch s → (triv s x).1 = f x
  chart : S × Y → OpenPartialHomeomorph X (TotalModel n m)
  chart_source : ∀ (i : S × Y) (x : X), x ∈ (chart i).source ↔
    f x ∈ patch i.1 ∧ (triv i.1 x).2 ∈ (chartAt (Coord m) i.2).source
  chart_eq : ∀ (i : S × Y) (x : X), x ∈ (chart i).source →
    chart i x = (chartAt (Coord n) i.1 (f x),
      chartAt (Coord m) i.2 (triv i.1 x).2)
  smooth_coordinates : ∀ (i : S × Y) (x : X), x ∈ (chart i).source →
    ContDiffAt ℝ ∞
      (fun z => chart i ((chartAt (TotalModel n m) x).symm z))
      (chartAt (TotalModel n m) x x) ∧
    ContDiffAt ℝ ∞
      (fun z => chartAt (TotalModel n m) x ((chart i).symm z)) (chart i x)
  J : S × Y → TotalModel n m → Coord m →L[ℝ] Coord m
  smooth_J : ∀ i, ∀ z ∈ (chart i).target, ContDiffAt ℝ ∞ (J i) z
  square_J : ∀ i, ∀ z ∈ (chart i).target, ∀ a : Coord m, J i z (J i z a) = -a
  change_J : ∀ (i j : S × Y) (x : X), x ∈ (chart i).source →
    x ∈ (chart j).source → ∀ a : Coord m,
      let T := transitionD (chart i) (chart j) x
      T (0, J i (chart i x) a) = (0, J j (chart j x) (T (0, a)).2)
  integrable : ∀ i, ∀ z ∈ (chart i).target, ∀ a b : Coord m,
    verticalNijenhuis (J i) z a b = 0

/-- Smoothness of the base path, including the one-sided endpoint convention. -/
def SmoothBase (n : ℕ) {S : Type u} [TopologicalSpace S]
    [ChartedSpace (Coord n) S] (γ : ℝ → S) : Prop :=
  ContinuousOn γ timeInterval ∧
  ∀ s : S, ∀ t ∈ timeInterval, γ t ∈ (chartAt (Coord n) s).source →
    SmoothInChart (fun r => chartAt (Coord n) s (γ r)) t

variable {n m : ℕ}

private theorem coordStar_add (a b : Coord n) :
    star (a + b) = star a + star b := by
  funext j
  exact star_add (a j) (b j)

/-- The diagonal real subspace in complex velocity coordinates. -/
def velocityPair (n : ℕ) : Coord n →L[ℝ] (Coord n × Coord n) where
  toFun b := (b, star b)
  map_add' := by
    intro a b
    change (a + b, star (a + b)) = (a + b, star a + star b)
    rw [coordStar_add]
  map_smul' := by
    intro r b
    change (r • b, star (r • b)) = (r • b, r • star b)
    have h : star (r • b) = r • star b := by
      funext j
      change star (r • b j) = r • star (b j)
      rw [star_smul, star_trivial]
    rw [h]
  cont := by
    have h : Continuous (fun b : Coord n => star b) := by
      apply continuous_pi
      intro j
      exact continuous_star.comp (continuous_apply j)
    exact continuous_id.prodMk h

/-- In a real chart with model W, its complexification is W ⊕ conjugate W.
The second component has conjugate scalar multiplication. The two columns
of M are independent complex matrices. -/
def positive (M : LiftMatrix n m) (b : Coord n) :
    TotalModel n m × TotalModel n m :=
  (M (b, 0), M (0, star b))

theorem positive_add (M : LiftMatrix n m) (a b : Coord n) :
    positive M (a + b) = positive M a + positive M b := by
  apply Prod.ext
  · change M (a + b, 0) = M (a, 0) + M (b, 0)
    rw [← map_add]
    change M (a + b, 0) = M (a + b, (0 : Coord n) + 0)
    rw [add_zero]
  · change M (0, star (a + b)) = M (0, star a) + M (0, star b)
    rw [coordStar_add, ← map_add]
    change M (0, star a + star b) = M ((0 : Coord n) + 0, star a + star b)
    rw [add_zero]

theorem positive_smul (M : LiftMatrix n m) (z : ℂ) (b : Coord n) :
    positive M (z • b) =
      (z • (positive M b).1, star z • (positive M b).2) := by
  have he : star (z • b) = star z • star b := by
    funext j
    change star (z * b j) = star z * star (b j)
    rw [star_mul, mul_comm]
  apply Prod.ext
  · change M (z • b, 0) = z • M (b, 0)
    rw [← map_smul]
    change M (z • b, 0) = M (z • b, z • (0 : Coord n))
    rw [smul_zero]
  · change M (0, star (z • b)) = star z • M (0, star b)
    rw [he, ← map_smul]
    change M (0, star z • star b) = M (star z • (0 : Coord n), star z • star b)
    rw [smul_zero]

/-- Combining arbitrary coefficient blocks shows that the matrix convention
allows the mixed term in the paper's horizontal equation. -/
def combineBlocks (L K : Coord n →L[ℂ] TotalModel n m) : LiftMatrix n m :=
  L.comp (ContinuousLinearMap.fst ℂ (Coord n) (Coord n)) +
    K.comp (ContinuousLinearMap.snd ℂ (Coord n) (Coord n))

theorem positive_combineBlocks (L K : Coord n →L[ℂ] TotalModel n m)
    (b : Coord n) : positive (combineBlocks L K) b = (L b, K (star b)) := by
  change (L b + K 0, L 0 + K (star b)) = (L b, K (star b))
  simp only [map_zero, add_zero, zero_add]

/-- For complexification coordinates (u,v), these are twice the real and
imaginary parts. This convention lets real Jacobians act componentwise. -/
def doubledParts (p : TotalModel n m × TotalModel n m) :
    TotalModel n m × TotalModel n m :=
  (p.1 + p.2, Complex.I • (p.2 - p.1))

def realBlock (M : LiftMatrix n m) : Coord n →L[ℝ] TotalModel n m :=
  (M.restrictScalars ℝ).comp (velocityPair n)

/-- Adding the positive lift to its conjugate gives the real lift. -/
theorem realBlock_apply (M : LiftMatrix n m) (b : Coord n) :
    realBlock M b = (doubledParts (positive M b)).1 := by
  change M (b, star b) = M (b, 0) + M (0, star b)
  rw [← map_add]
  change M (b, star b) = M (b + 0, 0 + star b)
  rw [add_zero, zero_add]

variable {X S Y : Type u}
  [TopologicalSpace X] [T2Space X] [ChartedSpace (TotalModel n m) X]
  [IsManifold 𝓘(ℝ,TotalModel n m) ∞ X]
  [TopologicalSpace S] [T2Space S] [ChartedSpace (Coord n) S]
  [IsManifold 𝓘(ℂ,Coord n) 1 S]
  [TopologicalSpace Y] [T2Space Y] [ChartedSpace (Coord m) Y]
  [IsManifold 𝓘(ℝ,Coord m) ∞ Y]
  {f : X → S}

theorem ComplexBundle.covers (P : ComplexBundle n m Y f) (x : X) :
    ∃ i : S × Y, x ∈ (P.chart i).source := by
  let i : S × Y := (f x, (P.triv (f x) x).2)
  exact ⟨i, (P.chart_source i x).mpr
    ⟨P.mem_patch (f x), mem_chart_source (Coord m) i.2⟩⟩

theorem ComplexBundle.inBase (P : ComplexBundle n m Y f)
    (i : S × Y) (x : X) (hx : x ∈ (P.chart i).source) :
    f x ∈ (chartAt (Coord n) i.1).source :=
  P.patch_in i.1 ((P.chart_source i x).mp hx).1

/-- The differential of the actual bundle projection in the specified charts. -/
def ComplexBundle.projectionD (P : ComplexBundle n m Y f)
    (i : S × Y) (x : X) : TotalModel n m →L[ℝ] Coord n :=
  fderiv ℝ (fun z => chartAt (Coord n) i.1 (f ((P.chart i).symm z)))
    (P.chart i x)

/-- A smooth complex-linear lift of the positive base tangent into the
complexification of the real total tangent. The positive base vector has
doubled real and imaginary parts (b, -I b). The overlap equation uses the
actual real chart derivatives on both spaces. -/
structure OneZeroConnection (P : ComplexBundle n m Y f) where
  coeff : S × Y → TotalModel n m → LiftMatrix n m
  smooth : ∀ (i : S × Y) (x : X), x ∈ (P.chart i).source →
    ContDiffAt ℝ ∞ (coeff i) (P.chart i x)
  projects : ∀ (i : S × Y) (x : X), x ∈ (P.chart i).source →
    ∀ b : Coord n,
      let w := doubledParts (positive (coeff i (P.chart i x)) b)
      (P.projectionD i x w.1, P.projectionD i x w.2) = (b, -(Complex.I • b))
  compatible : ∀ (i j : S × Y) (x : X), x ∈ (P.chart i).source →
    x ∈ (P.chart j).source → ∀ b : Coord n,
      let T := transitionD (P.chart i) (P.chart j) x
      let D := transitionD (chartAt (Coord n) i.1) (chartAt (Coord n) j.1) (f x)
      let w := doubledParts (positive (coeff i (P.chart i x)) b)
      doubledParts (positive (coeff j (P.chart j x)) (D b)) = (T w.1, T w.2)

/-- A real tangent splitting with smoothly varying coefficient matrices.
The matrices are evaluated on the real diagonal (b, conjugate b). -/
structure RealSplitting (P : ComplexBundle n m Y f) where
  lift : S × Y → TotalModel n m → Coord n →L[ℝ] TotalModel n m
  smooth : ∀ i : S × Y, ∃ M : TotalModel n m → LiftMatrix n m,
    ∀ x : X, x ∈ (P.chart i).source →
      ContDiffAt ℝ ∞ M (P.chart i x) ∧
        ∀ b : Coord n, M (P.chart i x) (velocityPair n b) =
          lift i (P.chart i x) b
  projects : ∀ (i : S × Y) (x : X), x ∈ (P.chart i).source →
    ∀ b : Coord n, P.projectionD i x (lift i (P.chart i x) b) = b
  compatible : ∀ (i j : S × Y) (x : X), x ∈ (P.chart i).source →
    x ∈ (P.chart j).source → ∀ b : Coord n,
      lift j (P.chart j x)
        (transitionD (chartAt (Coord n) i.1) (chartAt (Coord n) j.1) (f x) b) =
      transitionD (P.chart i) (P.chart j) x (lift i (P.chart i x) b)

variable {P : ComplexBundle n m Y f}

/-- The paper's associated real connection. Taking the real part of the
complexified projection and change-of-frame equations proves that these
local horizontal maps form a global right inverse of df. -/
def OneZeroConnection.toReal (A : OneZeroConnection P) : RealSplitting P where
  lift i z := realBlock (A.coeff i z)
  smooth := by
    intro i
    exact ⟨A.coeff i, fun x hx => ⟨A.smooth i x hx, fun _ => rfl⟩⟩
  projects := by
    intro i x hi b
    change P.projectionD i x (realBlock (A.coeff i (P.chart i x)) b) = b
    rw [realBlock_apply]
    exact congrArg Prod.fst (A.projects i x hi b)
  compatible := by
    intro i j x hi hj b
    change realBlock (A.coeff j (P.chart j x))
        (transitionD (chartAt (Coord n) i.1) (chartAt (Coord n) j.1) (f x) b) =
      transitionD (P.chart i) (P.chart j) x
        (realBlock (A.coeff i (P.chart i x)) b)
    rw [realBlock_apply, realBlock_apply]
    exact congrArg Prod.fst (A.compatible i j x hi hj b)

/-- Smoothness of a total-space curve in real adapted coordinates. -/
def SmoothTotal (P : ComplexBundle n m Y f) (c : ℝ → X) : Prop :=
  ContinuousOn c timeInterval ∧
  ∀ t ∈ timeInterval, ∀ i : S × Y, c t ∈ (P.chart i).source →
    SmoothInChart (fun r => P.chart i (c r)) t

/-- The coordinate differential equation on an arbitrary time interval.
The base velocity is computed on the original unit interval. -/
def LiftEquation (P : ComplexBundle n m Y f)
    (H : S × Y → TotalModel n m → Coord n → TotalModel n m)
    (γ : ℝ → S) (J : Set ℝ) (c : ℝ → X) : Prop :=
  ContinuousOn c J ∧
  ∀ t ∈ J, f (c t) = γ t ∧
    ∀ i : S × Y, c t ∈ (P.chart i).source →
      HasDerivWithinAt (fun r => P.chart i (c r))
        (H i (P.chart i (c t))
          (velocity (fun r => chartAt (Coord n) i.1 (γ r)) t)) J t

def HorizontalOn (R : RealSplitting P) (γ : ℝ → S)
    (J : Set ℝ) (c : ℝ → X) : Prop :=
  LiftEquation P (fun i z b => R.lift i z b) γ J c

/-- Horizontality for the (1,0)-connection is the lift by its sum with
the conjugate, as in the paper's remark on real connections. -/
def IsHorizontalOn (A : OneZeroConnection P) (γ : ℝ → S)
    (J : Set ℝ) (c : ℝ → X) : Prop :=
  LiftEquation P (fun i z b => (doubledParts (positive (A.coeff i z) b)).1) γ J c

theorem horizontal_iff (A : OneZeroConnection P) (γ : ℝ → S)
    (J : Set ℝ) (c : ℝ → X) :
    IsHorizontalOn A γ J c ↔ HorizontalOn A.toReal γ J c := by
  have e : (fun (i : S × Y) (z : TotalModel n m) (b : Coord n) =>
      (doubledParts (positive (A.coeff i z) b)).1) =
      (fun i z b => A.toReal.lift i z b) := by
    funext i z b
    exact (realBlock_apply (A.coeff i z) b).symm
  unfold IsHorizontalOn HorizontalOn
  rw [e]

/-- Completeness quantifies only over starting points at time zero. -/
def CompleteConnection (A : OneZeroConnection P) : Prop :=
  ∀ γ : ℝ → S, SmoothBase n γ → ∀ x : X, f x = γ 0 →
    ∃ c : ℝ → X, c 0 = x ∧ SmoothTotal P c ∧ IsHorizontalOn A γ timeInterval c

def CompleteAtZero (R : RealSplitting P) : Prop :=
  ∀ γ : ℝ → S, SmoothBase n γ → ∀ x : X, f x = γ 0 →
    ∃ c : ℝ → X, c 0 = x ∧ SmoothTotal P c ∧ HorizontalOn R γ timeInterval c

theorem complete_real {A : OneZeroConnection P} (h : CompleteConnection A) :
    CompleteAtZero A.toReal := by
  intro γ hg x hx
  obtain ⟨c, hc, hs, hh⟩ := h γ hg x hx
  exact ⟨c, hc, hs, (horizontal_iff A γ timeInterval c).mp hh⟩

private theorem memZero : (0 : ℝ) ∈ timeInterval :=
  ⟨le_rfl, zero_le_one⟩

private theorem memOne : (1 : ℝ) ∈ timeInterval :=
  ⟨zero_le_one, le_rfl⟩

private theorem convexTime : Convex ℝ timeInterval := convex_Icc 0 1

private theorem uniqueDiffTime : UniqueDiffOn ℝ timeInterval :=
  uniqueDiffOn_Icc zero_lt_one

private def seg (a b t : ℝ) : ℝ := a + t * (b - a)

private theorem seg_zero (a b : ℝ) : seg a b 0 = a := by
  simp [seg]

private theorem seg_one (a b : ℝ) : seg a b 1 = b := by
  unfold seg
  ring

private theorem seg_deriv (a b t : ℝ) : HasDerivAt (seg a b) (b - a) t := by
  change HasDerivAt (fun r : ℝ => a + r * (b - a)) (b - a) t
  simpa using (((hasDerivAt_id t).mul_const (b - a)).const_add a)

private theorem seg_cont (a b : ℝ) : Continuous (seg a b) :=
  continuous_iff_continuousAt.mpr fun t => (seg_deriv a b t).continuousAt

private theorem seg_maps {J : Set ℝ} {a b : ℝ}
    (hJ : Convex ℝ J) (ha : a ∈ J) (hb : b ∈ J) :
    MapsTo (seg a b) timeInterval J := by
  intro t ht
  have e : seg a b t = (1 - t) • a + t • b := by
    simp only [seg, smul_eq_mul]
    ring
  rw [e]
  exact hJ ha hb (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)

/-- Iterated within derivatives of an affine pullback acquire successive
powers of the slope. This includes negative and zero slopes. -/
private theorem smooth_affine {F : Type v}
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {a b : ℝ} {p : ℝ → F} {D : Set ℝ}
    (hm : MapsTo (seg a b) timeInterval timeInterval)
    (hs : D ⊆ timeInterval)
    (ho : ∀ t ∈ D, D ∈ 𝓝[timeInterval] t)
    (hp : ∀ t ∈ D, SmoothInChart p (seg a b t)) :
    ∀ t ∈ D, SmoothInChart (p ∘ seg a b) t := by
  let v := velocity (F := F)
  let g := seg a b
  let d := b - a
  have step (k : ℕ)
      (hk : EqOn (v^[k] (p ∘ g))
        (fun r => d ^ k • (v^[k] p) (g r)) D)
      (t : ℝ) (ht : t ∈ D) :
      HasDerivWithinAt (v^[k] (p ∘ g))
        (d ^ (k + 1) • (v^[k + 1] p) (g t)) timeInterval t := by
    have h : HasDerivWithinAt (v^[k] p)
        (v (v^[k] p) (g t)) timeInterval (g t) :=
      (hp t ht k).hasDerivWithinAt
    have h' : HasDerivWithinAt ((v^[k] p) ∘ g)
        (d • v (v^[k] p) (g t)) timeInterval t :=
      h.scomp t (seg_deriv a b t).hasDerivWithinAt hm
    have he : (v^[k] (p ∘ g)) =ᶠ[𝓝[timeInterval] t]
        (fun r => d ^ k • ((v^[k] p) ∘ g) r) := by
      filter_upwards [ho t ht] with r hr
      exact hk hr
    rw [Function.iterate_succ_apply', pow_succ, mul_smul]
    exact (h'.const_smul (d ^ k)).congr_of_eventuallyEq he (hk ht)
  have iter (k : ℕ) : EqOn (v^[k] (p ∘ g))
      (fun r => d ^ k • (v^[k] p) (g r)) D := by
    induction k with
    | zero =>
      intro t ht
      change p (g t) = d ^ 0 • p (g t)
      rw [pow_zero, one_smul]
    | succ k ih =>
      intro t ht
      rw [Function.iterate_succ_apply']
      exact (step k ih t ht).derivWithin (uniqueDiffTime t (hs ht))
  intro t ht k
  exact (step k (iter k) t ht).differentiableWithinAt

variable {R : RealSplitting P} {γ : ℝ → S}

private theorem base_segment {a b : ℝ} (hg : SmoothBase n γ)
    (hm : MapsTo (seg a b) timeInterval timeInterval) :
    SmoothBase n (γ ∘ seg a b) := by
  have hc : ContinuousOn (γ ∘ seg a b) timeInterval :=
    hg.1.comp (seg_cont a b).continuousOn hm
  refine ⟨hc, ?_⟩
  intro s
  let e := chartAt (Coord n) s
  let D : Set ℝ := timeInterval ∩ (γ ∘ seg a b) ⁻¹' e.source
  have hD : ∀ t ∈ D, D ∈ 𝓝[timeInterval] t := by
    intro t ht
    have hmem : (γ ∘ seg a b) t ∈ e.source := ht.2
    exact inter_mem self_mem_nhdsWithin (hc t ht.1 (e.open_source.mem_nhds hmem))
  have hp : ∀ t ∈ D, SmoothInChart (fun r => e (γ r)) (seg a b t) := by
    intro t ht
    exact hg.2 s _ (hm ht.1) ht.2
  intro t ht hmem
  exact smooth_affine (p := fun r => e (γ r)) (D := D)
    hm (fun _ h => h.1) hD hp t ⟨ht, hmem⟩

/-- Real linearity of the associated splitting and the chain rule preserve
horizontality under either orientation of an affine segment. -/
private theorem lift_segment {a b : ℝ} {J : Set ℝ} {c : ℝ → X}
    (hg : SmoothBase n γ) (hJ : J ⊆ timeInterval)
    (hm : MapsTo (seg a b) timeInterval J) (hc : HorizontalOn R γ J c) :
    HorizontalOn R (γ ∘ seg a b) timeInterval (c ∘ seg a b) := by
  have hm' : MapsTo (seg a b) timeInterval timeInterval :=
    fun _ ht => hJ (hm ht)
  refine ⟨hc.1.comp (seg_cont a b).continuousOn hm, ?_⟩
  intro t ht
  have ht' := hm ht
  have hl := hc.2 (seg a b t) ht'
  refine ⟨hl.1, ?_⟩
  intro i hi
  have hb : γ (seg a b t) ∈ (chartAt (Coord n) i.1).source := by
    rw [← hl.1]
    exact P.inBase i _ hi
  let p : ℝ → Coord n := fun r => chartAt (Coord n) i.1 (γ r)
  have hp : DifferentiableWithinAt ℝ p timeInterval (seg a b t) :=
    hg.2 i.1 _ (hJ ht') hb 0
  have hv : velocity (p ∘ seg a b) t = (b - a) • velocity p (seg a b t) :=
    (hp.hasDerivWithinAt.scomp t (seg_deriv a b t).hasDerivWithinAt hm').derivWithin
      (uniqueDiffTime t ht)
  change HasDerivWithinAt ((fun r => P.chart i (c r)) ∘ seg a b)
    (R.lift i (P.chart i (c (seg a b t))) (velocity (p ∘ seg a b) t)) timeInterval t
  rw [hv, map_smul]
  exact (hl.2 i hi).scomp t (seg_deriv a b t).hasDerivWithinAt hm

/-- Local Lipschitz ODE comparison in one common adapted chart advances
any coincidence strictly to the right up to a prescribed upper bound.
The comparison uses within derivatives and also applies at time zero. -/
private theorem advance (hg : SmoothBase n γ)
    {c d : ℝ → X} (hc : HorizontalOn R γ timeInterval c)
    (hd : HorizontalOn R γ timeInterval d) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) (he : c a = d a) :
    ∃ z : ℝ, a < z ∧ z ≤ b ∧ c z = d z := by
  have hat : a ∈ timeInterval := ⟨ha, hab.le.trans hb⟩
  obtain ⟨i, hi⟩ := P.covers (c a)
  have hi' : d a ∈ (P.chart i).source := by
    rw [← he]
    exact hi
  obtain ⟨M, hM⟩ := R.smooth i
  let p : ℝ → TotalModel n m := fun t => P.chart i (c t)
  let q : ℝ → TotalModel n m := fun t => P.chart i (d t)
  let v : ℝ → Coord n := velocity (fun t => chartAt (Coord n) i.1 (γ t))
  let w : ℝ → Coord n × Coord n := (velocityPair n) ∘ v
  let G : ℝ → Prop := fun t =>
    c t ∈ (P.chart i).source ∧ d t ∈ (P.chart i).source
  have hbase : γ a ∈ (chartAt (Coord n) i.1).source := by
    rw [← (hc.2 a hat).1]
    exact P.inBase i _ hi
  have hv : ContinuousWithinAt v timeInterval a :=
    (hg.2 i.1 a hat hbase 1).continuousWithinAt
  have hw : ContinuousWithinAt w timeInterval a := by
    have hpv : ContinuousAt (velocityPair n) (v a) :=
      (velocityPair n).continuous.continuousAt
    exact Filter.Tendsto.comp hpv hv
  have hp : ContinuousWithinAt p timeInterval a :=
    ((hc.2 a hat).2 i hi).continuousWithinAt
  have hq : ContinuousWithinAt q timeInterval a :=
    ((hd.2 a hat).2 i hi').continuousWithinAt
  have ho := (P.chart i).open_source
  have hG : ∀ᶠ t in 𝓝[timeInterval] a, G t := by
    have h1 : ∀ᶠ t in 𝓝[timeInterval] a, c t ∈ (P.chart i).source :=
      hc.1 a hat (ho.mem_nhds hi)
    have h2 : ∀ᶠ t in 𝓝[timeInterval] a, d t ∈ (P.chart i).source :=
      hd.1 a hat (ho.mem_nhds hi')
    exact h1.and h2
  have ode (r : ℝ → X) (hr : HorizontalOn R γ timeInterval r)
      (t : ℝ) (ht : t ∈ timeInterval) (hit : r t ∈ (P.chart i).source) :
      HasDerivWithinAt (fun s => P.chart i (r s))
        (M (P.chart i (r t)) (w t)) timeInterval t := by
    have e : M (P.chart i (r t)) (w t) = R.lift i (P.chart i (r t)) (v t) :=
      (hM (r t) hit).2 (v t)
    rw [e]
    exact (hr.2 t ht).2 i hit
  obtain ⟨z, haz, hzb, hboth, heq⟩ :=
    Definition310.matrixComparison (M := M) (w := w) (p := p) (q := q) (G := G)
      ha hab hb (congrArg (fun x => P.chart i x) he)
      (hM (c a) hi).1 hw hp hq hG
      (fun t ht h => ode c hc t ht h.1)
      (fun t ht h => ode d hd t ht h.2)
  refine ⟨z, haz, hzb, ?_⟩
  calc
    c z = (P.chart i).symm (p z) := ((P.chart i).left_inv hboth.1).symm
    _ = (P.chart i).symm (q z) := congrArg (fun y => (P.chart i).symm y) heq
    _ = d z := (P.chart i).left_inv hboth.2

/-- The coincidence set is closed by continuity. On a compact initial
interval its last point must be the right endpoint by local uniqueness. -/
private theorem agree_from_zero (hg : SmoothBase n γ) {c d : ℝ → X}
    (hc : HorizontalOn R γ timeInterval c)
    (hd : HorizontalOn R γ timeInterval d) (h0 : c 0 = d 0) :
    EqOn c d timeInterval := by
  intro b hb
  have hsub : Icc (0 : ℝ) b ⊆ timeInterval := by
    intro t ht
    exact ⟨ht.1, ht.2.trans hb.2⟩
  let K : Set (Icc (0 : ℝ) b) := {t | c t.val = d t.val}
  have hc' : Continuous (fun t : Icc (0 : ℝ) b => c t.val) :=
    continuousOn_iff_continuous_restrict.mp (hc.1.mono hsub)
  have hd' : Continuous (fun t : Icc (0 : ℝ) b => d t.val) :=
    continuousOn_iff_continuous_restrict.mp (hd.1.mono hsub)
  have hK : IsClosed K := isClosed_eq hc' hd'
  have hn : K.Nonempty := ⟨⟨0, le_rfl, hb.1⟩, h0⟩
  have hval : ContinuousOn (fun t : Icc (0 : ℝ) b => t.val) K :=
    continuous_subtype_val.continuousOn
  obtain ⟨a, ha, hmax⟩ := hK.isCompact.exists_isMaxOn hn hval
  rcases a.property.2.eq_or_lt with he | hlt
  · rw [← he]
    exact ha
  · obtain ⟨z, haz, hzb, hz⟩ :=
      advance hg hc hd a.property.1 hlt hb.2 ha
    let y : Icc (0 : ℝ) b := ⟨z, a.property.1.trans haz.le, hzb⟩
    have hy : y ∈ K := hz
    have hle : y.val ≤ a.val := hmax hy
    exact (not_le.mpr haz hle).elim

/-- Joining any two times of the interval by an affine segment handles
both orientations, open endpoints and degenerate intervals. -/
theorem uniqueOnInterval (hg : SmoothBase n γ)
    {J : Set ℝ} (hJ : J ⊆ timeInterval) (hconv : Convex ℝ J)
    {c d : ℝ → X} (hc : HorizontalOn R γ J c) (hd : HorizontalOn R γ J d)
    {a : ℝ} (ha : a ∈ J) (he : c a = d a) : EqOn c d J := by
  intro b hb
  have hm := seg_maps hconv ha hb
  have hm' : MapsTo (seg a b) timeInterval timeInterval :=
    fun _ ht => hJ (hm ht)
  have hc' := lift_segment hg hJ hm hc
  have hd' := lift_segment hg hJ hm hd
  have h0 : (c ∘ seg a b) 0 = (d ∘ seg a b) 0 := by
    simpa only [Function.comp_apply, seg_zero] using he
  have h := agree_from_zero (base_segment hg hm') hc' hd' h0
  simpa only [Function.comp_apply, seg_one] using h memOne

/-- Lift backwards from a to zero and then lift the original path from the
resulting point. Uniqueness identifies the backward lift with the reversed
initial segment of the smooth whole-interval lift. This supplies smoothness
through a directly, including the two endpoint cases. -/
theorem existsAtTime (hcomplete : CompleteAtZero R) (hg : SmoothBase n γ)
    {a : ℝ} (ha : a ∈ timeInterval) {x : X} (hx : f x = γ a) :
    ∃ c : ℝ → X, c a = x ∧ SmoothTotal P c ∧ HorizontalOn R γ timeInterval c := by
  have hm := seg_maps convexTime ha memZero
  have hg' := base_segment hg hm
  have hx' : f x = (γ ∘ seg a 0) 0 := by
    simpa only [Function.comp_apply, seg_zero] using hx
  obtain ⟨k, hk0, _, hk⟩ := hcomplete (γ ∘ seg a 0) hg' x hx'
  have hk1 : f (k 1) = γ 0 := by
    simpa only [Function.comp_apply, seg_one] using (hk.2 1 memOne).1
  obtain ⟨c, hc0, hsc, hc⟩ := hcomplete γ hg (k 1) hk1
  have hc' := lift_segment hg (J := timeInterval) Subset.rfl hm hc
  have he : k 1 = (c ∘ seg a 0) 1 := by
    simpa only [Function.comp_apply, seg_one] using hc0.symm
  have hagree := uniqueOnInterval hg' (J := timeInterval)
    Subset.rfl convexTime hk hc' memOne he
  have hfirst : k 0 = c a := by
    simpa only [Function.comp_apply, seg_zero] using hagree memZero
  exact ⟨c, hfirst.symm.trans hk0, hsc, hc⟩

end RealBundleTransport

open RealBundleTransport

/-- Existence of a smooth horizontal lift through every prescribed point
and time, and uniqueness on every subinterval of the unit interval.
This is the prescribed-time lifting step used for horizontal transport
in the proof of Lemma 3.15. -/
theorem horizontalLiftThroughAnyTimeOnComplexBundle
    {n m : ℕ} {X S Y : Type u}
    [TopologicalSpace X] [T2Space X] [ChartedSpace (TotalModel n m) X]
    [IsManifold 𝓘(ℝ,TotalModel n m) ∞ X]
    [TopologicalSpace S] [T2Space S] [ChartedSpace (Coord n) S]
    [IsManifold 𝓘(ℂ,Coord n) 1 S]
    [TopologicalSpace Y] [T2Space Y] [ChartedSpace (Coord m) Y]
    [IsManifold 𝓘(ℝ,Coord m) ∞ Y]
    {f : X → S} (P : ComplexBundle n m Y f) (A : OneZeroConnection P)
    (hcomplete : CompleteConnection A) (γ : ℝ → S) (hg : SmoothBase n γ) :
    (∀ a ∈ timeInterval, ∀ x : X, f x = γ a →
      ∃ c : ℝ → X, c a = x ∧ SmoothTotal P c ∧ IsHorizontalOn A γ timeInterval c) ∧
    (∀ J : Set ℝ, J ⊆ timeInterval → Convex ℝ J →
      ∀ c d : ℝ → X, IsHorizontalOn A γ J c → IsHorizontalOn A γ J d →
        ∀ a ∈ J, c a = d a → EqOn c d J) := by
  constructor
  · intro a ha x hx
    obtain ⟨c, hca, hs, hh⟩ := existsAtTime (complete_real hcomplete) hg ha hx
    exact ⟨c, hca, hs, (horizontal_iff A γ timeInterval c).mpr hh⟩
  · intro J hJ hconv c d hc hd a ha he
    exact uniqueOnInterval hg hJ hconv
      ((horizontal_iff A γ J c).mp hc) ((horizontal_iff A γ J d).mp hd) ha he

end

end NzLean.HolomorphicConnections
