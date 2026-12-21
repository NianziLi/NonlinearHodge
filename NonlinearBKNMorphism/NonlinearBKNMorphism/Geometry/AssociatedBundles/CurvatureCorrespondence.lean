import NonlinearBKNMorphism.Geometry.AssociatedBundles.LocalLiftCurvature

noncomputable section
open Filter
open scoped Manifold Topology ContDiff
open NonlinearHodge.PaperGeometry
open NzLean.ComplexGeometry.AssociatedBundle
set_option synthInstance.maxHeartbeats 250000
set_option maxHeartbeats 2700000
namespace NzLean.DifferentialGeometry.Lemma232
universe u

section QuotientCalculus

variable {B L : Type u}
  [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedSpace ℂ B]
  [IsScalarTower ℝ ℂ B]
  [NormedAddCommGroup L] [NormedSpace ℝ L] [NormedSpace ℂ L]
  [IsScalarTower ℝ ℂ L]

omit [NormedSpace ℝ L] [IsScalarTower ℝ ℂ L] in
theorem linear_lift_exists (N : Submodule ℂ L) :
    ∃ r : (L ⧸ N) →ₗ[ℂ] L, N.mkQ.comp r = LinearMap.id := by
  apply LinearMap.exists_rightInverse_of_surjective
  apply le_antisymm le_top
  intro v _
  obtain ⟨w,hw⟩ := N.mkQ_surjective v
  exact ⟨w,hw⟩

def linearLift (N : Submodule ℂ L) : (L ⧸ N) →ₗ[ℂ] L :=
  Classical.choose (linear_lift_exists N)

theorem linearLift_spec (N : Submodule ℂ L) (v : L ⧸ N) :
    N.mkQ (linearLift N v) = v :=
  DFunLike.congr_fun (Classical.choose_spec (linear_lift_exists N)) v

omit [NormedSpace ℝ L] [IsScalarTower ℝ ℂ L] in
theorem projection_zero (N : Submodule ℂ L) (v : L) :
    N.mkQ v = 0 ↔ v ∈ N := by
  rw [← LinearMap.mem_ker, Submodule.ker_mkQ]

/-- Compute the derivative in linear coordinates on the quotient.
The image formula below removes the choice of linear lift. -/
def quotientDelta (N : Submodule ℂ L) (p : Bool) (f : B → L ⧸ N)
    (x v : B) : L ⧸ N :=
  N.mkQ (delta p (fun t => linearLift N (f t)) x v)

theorem quotientDelta_image [FiniteDimensional ℂ L] (N : Submodule ℂ L)
    {f : B → L} {x : B} (h : DifferentiableAt ℝ f x) (p : Bool) (v : B) :
    quotientDelta N p (fun t => N.mkQ (f t)) x v = N.mkQ (delta p f x v) := by
  let T := (linearLift N).comp N.mkQ
  change N.mkQ (delta p (fun t => T (f t)) x v) = _
  rw [delta_map T h p v]
  exact linearLift_spec N _

def quotientBracket (N : Submodule ℂ L) (m : L × L → L)
    (a b : L ⧸ N) : L ⧸ N :=
  N.mkQ (algebraBracket m (linearLift N a) (linearLift N b))

/-- Curvature computed from the projected connection coefficients. -/
def quotientLocal (N : Submodule ℂ L) (m : L × L → L)
    (a : Bool → B → B → L ⧸ N) (p q : Bool) (x u v : B) : L ⧸ N :=
  quotientDelta N p (a q v) x u - quotientDelta N q (a p u) x v +
    quotientBracket N m (a p u x) (a q v x)

end QuotientCalculus

section InfinitesimalKernel

/-- Differential of the actual orbit map at the identity. -/
def orbitDifferential (G Y : ComplexManifold.{u}) [Group G.carrier]
    [MulAction G.carrier Y.carrier] (j : Patch Y) (z : Y.model) :
    G.model →L[ℂ] Y.model :=
  fderiv ℂ (fun g => actionChart G Y j (g,z)) 0

/-- The ineffective Lie algebra is the common kernel of the orbit
differentials, in the identity coordinates of the group. -/
def ineffective (G Y : ComplexManifold.{u}) [Group G.carrier]
    [MulAction G.carrier Y.carrier] : Submodule ℂ G.model where
  carrier := {a | ∀ (j : Patch Y) (z : Y.model), z ∈ j.window →
    orbitDifferential G Y j z a = 0}
  zero_mem' := by
    intro j z hz
    exact map_zero _
  add_mem' := by
    intro a b ha hb j z hz
    rw [map_add, ha j z hz, hb j z hz, zero_add]
  smul_mem' := by
    intro r a ha j z hz
    rw [map_smul, ha j z hz, smul_zero]

variable {G Y : ComplexManifold.{u}} [Group G.carrier]
  [MulAction G.carrier Y.carrier]
  [NormedSpace ℝ G.model] [IsScalarTower ℝ ℂ G.model]
  [NormedSpace ℝ Y.model] [IsScalarTower ℝ ℂ Y.model]

/-- The kernel calculation of Lemma 2.28 in orbit coordinates. -/
theorem mem_ineffective (ha : ActionCharts G Y) (a : G.model) :
    a ∈ ineffective G Y ↔
      ∀ (j : Patch Y) (z : Y.model), z ∈ j.window → tau (actionChart G Y j) z a = 0 := by
  change (∀ (j : Patch Y) (z : Y.model), z ∈ j.window →
    orbitDifferential G Y j z a = 0) ↔ _
  have h (j : Patch Y) (z : Y.model) (hz : z ∈ j.window) :
      orbitDifferential G Y j z a = 0 ↔ tau (actionChart G Y j) z a = 0 := by
    have e : orbitDifferential G Y j z (-a) = tau (actionChart G Y j) z a :=
      negative_slice (actionChart G Y j) z a
        ((action_regular ha j z hz).differentiableAt (by norm_num))
    rw [map_neg] at e
    rw [← e, neg_eq_zero]
  exact ⟨fun h₀ j z hz => (h j z hz).1 (h₀ j z hz),
    fun h₀ j z hz => (h j z hz).2 (h₀ j z hz)⟩

theorem projection_eq (ha : ActionCharts G Y) (a b : G.model) :
    (ineffective G Y).mkQ a = (ineffective G Y).mkQ b ↔
      ∀ (j : Patch Y) (z : Y.model), z ∈ j.window →
        tau (actionChart G Y j) z a = tau (actionChart G Y j) z b := by
  rw [← sub_eq_zero, ← map_sub, projection_zero, mem_ineffective ha]
  simp only [map_sub, sub_eq_zero]

/-- The bracket descends through the infinitesimal kernel. Changing
representatives preserves the fields on an open neighborhood, hence
also their derivatives and their bracket. -/
theorem quotientBracket_image (hg : LieGroupCharts G) (ha : ActionCharts G Y)
    (a b : G.model) :
    quotientBracket (ineffective G Y) (multiplicationChart G)
      ((ineffective G Y).mkQ a) ((ineffective G Y).mkQ b) =
    (ineffective G Y).mkQ (algebraBracket (multiplicationChart G) a b) := by
  unfold quotientBracket
  apply (projection_eq ha _ _).2
  intro j z hz
  let N := ineffective G Y
  have eqv (v : G.model) :
      (fun t => tau (actionChart G Y j) t (linearLift N (N.mkQ v))) =ᶠ[𝓝 z]
      (fun t => tau (actionChart G Y j) t v) := by
    filter_upwards [j.window_open.mem_nhds hz] with t ht
    exact (projection_eq ha _ _).1 (linearLift_spec N (N.mkQ v)) j t ht
  rw [← chart_bracket hg ha j z hz, ← chart_bracket hg ha j z hz]
  exact fieldBracket_congr (eqv a) (eqv b)

variable {S : ComplexManifold.{u}}
  [NormedSpace ℝ S.model] [IsScalarTower ℝ ℂ S.model]

/-- The derivative and bracket terms of the principal curvature are
transported separately. The calculation holds in every bidegree. -/
theorem local_correspondence (hg : LieGroupCharts G) (ha : ActionCharts G Y)
    (a : S.model → S.model →L[ℝ] G.model) {x : S.model}
    (da : DifferentiableAt ℝ a x) (j : Patch Y) (z : Y.model)
    (hz : z ∈ j.window) (p q : Bool) (u v : S.model) :
    inducedLocal (actionChart G Y j) a p q x z u v =
      tau (actionChart G Y j) z (principalLocal (multiplicationChart G) a p q x u v) := by
  have hf := action_regular ha j z hz
  have hn : ∀ᶠ t in 𝓝 ((0 : G.model),z),
      ContDiffAt ℂ 2 (actionChart G Y j) t := hf.eventually (by simp)
  have hv (r : Bool) (w : S.model) : DifferentiableAt ℂ
      (fun t => tau (actionChart G Y j) t (component a r w x)) z :=
    tauRegular (actionChart G Y j) (component a r w x) z
      (hn.mono fun _ h => h.differentiableAt (by norm_num))
  simp only [inducedLocal, gamma_function]
  rw [delta_map (tau (actionChart G Y j) z) (component_diff da q v) p u,
    delta_map (tau (actionChart G Y j) z) (component_diff da p u) q v,
    (delta_holomorphic (hv q v) _).1, (delta_holomorphic (hv p u) _).1]
  unfold principalLocal
  rw [map_add, map_sub]
  exact congrArg (fun c =>
    tau (actionChart G Y j) z (delta p (component a q v) x u) -
    tau (actionChart G Y j) z (delta q (component a p u) x v) + c)
    (chart_bracket hg ha j z hz (component a p u x) (component a q v x))

theorem local_effective (hg : LieGroupCharts G) (ha : ActionCharts G Y)
    (a : S.model → S.model →L[ℝ] G.model) {x : S.model}
    (da : DifferentiableAt ℝ a x) (p q : Bool) (u v : S.model) :
    quotientLocal (ineffective G Y) (multiplicationChart G)
      (fun r w t => (ineffective G Y).mkQ (component a r w t)) p q x u v =
    (ineffective G Y).mkQ (principalLocal (multiplicationChart G) a p q x u v) := by
  unfold quotientLocal principalLocal
  rw [quotientDelta_image (ineffective G Y) (component_diff da q v) p u,
    quotientDelta_image (ineffective G Y) (component_diff da p u) q v,
    quotientBracket_image hg ha, map_add, map_sub]

end InfinitesimalKernel

section Bundle

variable {S G : ComplexManifold.{u}} {P E : Type u} [Group G.carrier]
  [NormedSpace ℝ S.model] [IsScalarTower ℝ ℂ S.model]
  [NormedSpace ℝ G.model] [IsScalarTower ℝ ℂ G.model]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace P] [ChartedSpace E P]
  (D : Principal S G P E)

/-- A germ of a smooth local section in base and principal charts.
The point and its chart membership are included so that each evaluation
is made on the domain of the corresponding coordinate expression. -/
structure Gauge where
  i : Patch S
  p : P
  coord : S.model → E
  x : S.model
  base_mem : x ∈ i.window
  target_mem : coord x ∈ (chartAt E p).target
  smooth : ∀ᶠ t in 𝓝 x, ContDiffAt ℝ ∞ coord t
  projects : ∀ᶠ t in 𝓝 x, D.proj ((chartAt E p).symm (coord t)) = i.back t

def localSection (c : Gauge D) (t : S.model) : P :=
  (chartAt E c.p).symm (c.coord t)

/-- The principal connection form in the coordinates used by the
smoothness field of AssociatedBundle.PrincipalConnection. -/
def chartForm (A : PrincipalConnection D) (p : P) (w : E) : E →L[ℝ] G.model :=
  (A.omega ((chartAt E p).symm w)).comp
    (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) (chartAt E p).symm w)

/-- Pullback of the actual principal form along the gauge section. -/
def potential (A : PrincipalConnection D) (c : Gauge D)
    (t : S.model) : S.model →L[ℝ] G.model :=
  (chartForm D A c.p (c.coord t)).comp (fderiv ℝ c.coord t)

theorem potential_diff (A : PrincipalConnection D) (c : Gauge D) :
    DifferentiableAt ℝ (potential D A c) c.x := by
  have hs : ContDiffAt ℝ ∞ c.coord c.x := c.smooth.self_of_nhds
  have ho : ContDiffAt ℝ ∞ (chartForm D A c.p) (c.coord c.x) :=
    (A.smooth c.p).contDiffAt ((chartAt E c.p).open_target.mem_nhds c.target_mem)
  have d₁ : DifferentiableAt ℝ (fun t => chartForm D A c.p (c.coord t)) c.x :=
    (ho.differentiableAt (by simp)).comp c.x (hs.differentiableAt (by simp))
  have d₂ : DifferentiableAt ℝ (fderiv ℝ c.coord) c.x :=
    (hs.fderiv_right (m := 1) (by simp)).differentiableAt (by norm_num)
  exact d₁.clm_comp d₂

abbrev AdCoefficients := Gauge D → S.model → S.model → G.model

def principalCurvature (A : PrincipalConnection D) (p q : Bool) : AdCoefficients D :=
  fun c u v => principalLocal (multiplicationChart G) (potential D A c) p q c.x u v

variable (Y : ComplexManifold.{u}) [MulAction G.carrier Y.carrier]
  [NormedSpace ℝ Y.model] [IsScalarTower ℝ ℂ Y.model]

/-- Coordinates together with the represented point of the actual
associated fiber P ×_G Y. -/
structure AssociatedPoint where
  gauge : Gauge D
  j : Patch Y
  z : Y.model
  hz : z ∈ j.window
  point : Fiber D Y (gauge.i.back gauge.x)
  represents : point.val = q D Y (localSection D gauge gauge.x) (j.back z)

def representedPoint (c : Gauge D) (j : Patch Y) (z : Y.model)
    (hz : z ∈ j.window) : AssociatedPoint D Y := by
  refine ⟨c,j,z,hz,⟨q D Y (localSection D c c.x) (j.back z),?_⟩,rfl⟩
  change D.proj (localSection D c c.x) = c.i.back c.x
  exact c.projects.self_of_nhds

abbrev VerticalCoefficients := AssociatedPoint D Y → S.model → S.model → Y.model

def tauCoefficients (R : AdCoefficients D) : VerticalCoefficients D Y :=
  fun t u v => tau (actionChart G Y t.j) t.z (R t.gauge u v)

/-- Vertical projection of the bracket of the induced horizontal lifts.
The lifting-condition calculation identifies this with the expression
using the almost connection and the Dolbeault operator. -/
def associatedCurvature (A : PrincipalConnection D) (p q : Bool) :
    VerticalCoefficients D Y :=
  fun t u v => liftCurvature (actionChart G Y t.j) (potential D A t.gauge)
    p q t.gauge.x t.z u v

/-- Involutivity of the inverse-image distribution of the induced
Dolbeault operator in every local associated-bundle chart. -/
def Integrable (A : PrincipalConnection D) : Prop :=
  ∀ t : AssociatedPoint D Y, Involutive (actionChart G Y t.j)
    (potential D A t.gauge) t.gauge.x t.z

def IneffectiveValued (R : AdCoefficients D) : Prop :=
  ∀ c u v, R c u v ∈ ineffective G Y

/-- Realize the effective principal bundle as the image in the bundle
of frames of the associated fibers. Retaining the base point also
handles an empty fiber manifold. -/
def frameImage (p : P) : S.carrier × (Y.carrier → Total D Y) :=
  (D.proj p, q D Y p)

abbrev EffectiveP := ↥(Set.range (frameImage D Y))

def projectFrame (p : P) : EffectiveP D Y := ⟨frameImage D Y p, p, rfl⟩

omit [NormedSpace ℝ Y.model] [IsScalarTower ℝ ℂ Y.model] in
/-- The frame projection identifies precisely the ineffective group
translations in a principal frame. -/
theorem projectFrame_kernel (s : S.carrier) (c : Frame D s) (g : G.carrier) :
    projectFrame D Y (D.right (c.sec s) g) = projectFrame D Y (c.sec s) ↔
      ∀ y : Y.carrier, g • y = y := by
  have e (y : Y.carrier) : q D Y (D.right (c.sec s) g) y = q D Y (c.sec s) (g • y) := by
    change Quotient.mk (orbit D Y) (D.right (c.sec s) g,y) =
      Quotient.mk (orbit D Y) (c.sec s,g • y)
    symm
    apply Quotient.sound
    exact ⟨g,rfl,rfl⟩
  constructor
  · intro h y
    have h' := congrArg (fun a : EffectiveP D Y => a.val.2 y) h
    apply (sectionPoint_bijective D Y s c).1
    apply Subtype.ext
    exact (e y).symm.trans h'
  · intro h
    apply Subtype.ext
    apply Prod.ext
    · exact D.over _ _
    · funext y
      exact (e y).trans (congrArg (q D Y (c.sec s)) (h y))

/-- A projected local frame together with a local lift to the original
principal bundle. Curvature vanishing can be tested in these frames. -/
structure EffectiveGauge where
  gauge : Gauge D
  frame : S.model → EffectiveP D Y
  projection : ∀ᶠ t in 𝓝 gauge.x,
    frame t = projectFrame D Y (localSection D gauge t)

def projectedGauge (c : Gauge D) : EffectiveGauge D Y :=
  ⟨c, fun t => projectFrame D Y (localSection D c t),
    Filter.Eventually.of_forall (fun _ => rfl)⟩

/-- Connection coefficients of the induced connection on P_eff in a
projected gauge, with values in the quotient Lie algebra. -/
def effectiveConnection (A : PrincipalConnection D) (c : EffectiveGauge D Y)
    (p : Bool) (v x : S.model) : G.model ⧸ ineffective G Y :=
  (ineffective G Y).mkQ (component (potential D A c.gauge) p v x)

abbrev EffectiveCoefficients :=
  EffectiveGauge D Y → S.model → S.model → G.model ⧸ ineffective G Y

def effectiveCurvature (A : PrincipalConnection D) (p q : Bool) :
    EffectiveCoefficients D Y :=
  fun c u v => quotientLocal (ineffective G Y) (multiplicationChart G)
    (effectiveConnection D Y A c) p q c.gauge.x u v

theorem associated_formula (ha : ActionCharts G Y) (A : PrincipalConnection D)
    (p q : Bool) (t : AssociatedPoint D Y) (u v : S.model) :
    associatedCurvature D Y A p q t u v =
      inducedLocal (actionChart G Y t.j) (potential D A t.gauge)
        p q t.gauge.x t.z u v :=
  liftCurvature_formula (action_regular ha t.j t.z t.hz)
    (potential D A t.gauge) p q t.gauge.x u v

theorem transport (hg : LieGroupCharts G) (ha : ActionCharts G Y)
    (A : PrincipalConnection D) (p q : Bool) :
    associatedCurvature D Y A p q = tauCoefficients D Y (principalCurvature D A p q) := by
  funext t u v
  exact (associated_formula D Y ha A p q t u v).trans
    (local_correspondence (S := S) hg ha (potential D A t.gauge)
      (potential_diff D A t.gauge) t.j t.z t.hz p q u v)

theorem integrable_iff_curvature (ha : ActionCharts G Y) (A : PrincipalConnection D) :
    Integrable D Y A ↔ associatedCurvature D Y A false false = 0 := by
  constructor
  · intro h
    funext t u v
    exact (associated_formula D Y ha A false false t u v).trans
      ((involutive_iff (potential_diff D A t.gauge)
        (action_regular ha t.j t.z t.hz)).1 (h t) u v)
  · intro h t
    apply (involutive_iff (potential_diff D A t.gauge)
      (action_regular ha t.j t.z t.hz)).2
    intro u v
    exact (associated_formula D Y ha A false false t u v).symm.trans
      (congrArg (fun R : VerticalCoefficients D Y => R t u v) h)

theorem tau_zero_iff (ha : ActionCharts G Y) (R : AdCoefficients D) :
    tauCoefficients D Y R = 0 ↔ IneffectiveValued D Y R := by
  constructor
  · intro h c u v
    apply (mem_ineffective ha _).2
    intro j z hz
    exact congrArg (fun T : VerticalCoefficients D Y =>
      T (representedPoint D Y c j z hz) u v) h
  · intro h
    funext t u v
    exact (mem_ineffective ha _).1 (h t.gauge u v) t.j t.z t.hz

/-- Curvature of the quotient connection is the image of the original
curvature. Both its derivative and bracket were computed on the quotient. -/
theorem projected_curvature (hg : LieGroupCharts G) (ha : ActionCharts G Y)
    (A : PrincipalConnection D) (p q : Bool) (c : EffectiveGauge D Y)
    (u v : S.model) :
    effectiveCurvature D Y A p q c u v =
      (ineffective G Y).mkQ (principalCurvature D A p q c.gauge u v) :=
  local_effective (S := S) hg ha (potential D A c.gauge)
    (potential_diff D A c.gauge) p q u v

theorem ineffective_iff_effective_zero (hg : LieGroupCharts G) (ha : ActionCharts G Y)
    (A : PrincipalConnection D) (p q : Bool) :
    IneffectiveValued D Y (principalCurvature D A p q) ↔
      effectiveCurvature D Y A p q = 0 := by
  constructor
  · intro h
    funext c u v
    exact (projected_curvature D Y hg ha A p q c u v).trans
      ((projection_zero (ineffective G Y) _).2 (h c.gauge u v))
  · intro h c u v
    have h₀ : effectiveCurvature D Y A p q (projectedGauge D Y c) u v = 0 :=
      congrArg (fun R : EffectiveCoefficients D Y => R (projectedGauge D Y c) u v) h
    exact (projection_zero (ineffective G Y) _).1
      ((projected_curvature D Y hg ha A p q (projectedGauge D Y c) u v).symm.trans h₀)

/-- Lemma 2.32. The three curvature identities are in order (1,1),
(0,2), (2,0). The final two equivalences are the integrability criteria
in the original and the effective adjoint bundles. -/
theorem curvatureCorrespondence (hg : LieGroupCharts G) (ha : ActionCharts G Y)
    (A : PrincipalConnection D) :
    associatedCurvature D Y A true false =
        tauCoefficients D Y (principalCurvature D A true false) ∧
    associatedCurvature D Y A false false =
        tauCoefficients D Y (principalCurvature D A false false) ∧
    associatedCurvature D Y A true true =
        tauCoefficients D Y (principalCurvature D A true true) ∧
    (Integrable D Y A ↔ IneffectiveValued D Y (principalCurvature D A false false)) ∧
    (Integrable D Y A ↔ effectiveCurvature D Y A false false = 0) := by
  have h : Integrable D Y A ↔
      IneffectiveValued D Y (principalCurvature D A false false) := by
    rw [integrable_iff_curvature D Y ha A, transport D Y hg ha A false false]
    exact tau_zero_iff D Y ha _
  exact ⟨transport D Y hg ha A true false,
    transport D Y hg ha A false false,
    transport D Y hg ha A true true, h,
    h.trans (ineffective_iff_effective_zero D Y hg ha A false false)⟩

end Bundle

end NzLean.DifferentialGeometry.Lemma232

end
