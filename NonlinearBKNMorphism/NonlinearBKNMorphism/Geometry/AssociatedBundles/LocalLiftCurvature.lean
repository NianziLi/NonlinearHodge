import NonlinearBKNMorphism.Geometry.AssociatedBundles.CurvatureActionCharts

noncomputable section
open Filter
open scoped Manifold Topology ContDiff
open NonlinearHodge.PaperGeometry
open NzLean.ComplexGeometry.AssociatedBundle
set_option synthInstance.maxHeartbeats 250000
set_option maxHeartbeats 2700000
namespace NzLean.DifferentialGeometry.Lemma232
universe u

section LocalCurvature

variable {B L V W : Type u}
  [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedSpace ℂ B]
  [IsScalarTower ℝ ℂ B]
  [NormedAddCommGroup L] [NormedSpace ℝ L] [NormedSpace ℂ L]
  [IsScalarTower ℝ ℂ L]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedSpace ℂ V]
  [IsScalarTower ℝ ℂ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedSpace ℂ W]
  [IsScalarTower ℝ ℂ W]

/-- Evaluation of the principal potential on a vector of a given type. -/
def component (a : B → B →L[ℝ] L) (p : Bool) (v x : B) : L :=
  splitC p (a x v) (a x (Complex.I • v))

omit [IsScalarTower ℝ ℂ B] in
theorem component_diff {a : B → B →L[ℝ] L} {x : B}
    (h : DifferentiableAt ℝ a x) (p : Bool) (v : B) :
    DifferentiableAt ℝ (component a p v) x := by
  have ev (w : B) : DifferentiableAt ℝ (fun t => a t w) x :=
    h.clm_apply (differentiableAt_const w)
  cases p
  · exact ((ev v).add ((ev (Complex.I • v)).const_smul Complex.I)).const_smul
      ((2 : ℂ)⁻¹)
  · exact ((ev v).sub ((ev (Complex.I • v)).const_smul Complex.I)).const_smul
      ((2 : ℂ)⁻¹)

/-- Differentiate the action on the horizontal group velocity from
Lemma 2.30, then split the resulting real lift into its two types. -/
def verticalValue (F : L × V → V) (p : Bool) (a : B →L[ℝ] L)
    (v : B) (z : V) : V :=
  splitC p (fderiv ℂ F (0,z) (-a v,0))
    (fderiv ℂ F (0,z) (-a (Complex.I • v),0))

omit [IsScalarTower ℝ ℂ B] in
theorem vertical_formula (F : L × V → V) (p : Bool) (a : B →L[ℝ] L)
    (v : B) (z : V) :
    verticalValue F p a v z = tau F z (splitC p (a v) (a (Complex.I • v))) := by
  unfold verticalValue
  rw [horizontalSign, horizontalSign, splitC_map]

def gamma (F : L × V → V) (a : B → B →L[ℝ] L)
    (p : Bool) (v x : B) (z : V) : V :=
  verticalValue F p (a x) v z

theorem gamma_function (F : L × V → V) (a : B → B →L[ℝ] L)
    (p : Bool) (v x : B) :
    gamma F a p v x = fun z => tau F z (component a p v x) :=
  funext fun z => vertical_formula F p (a x) v z

theorem gamma_regular [FiniteDimensional ℂ L] [FiniteDimensional ℂ V]
    {F : L × V → V} {z : V} (hf : ContDiffAt ℂ 2 F (0,z))
    (a : B → B →L[ℝ] L) (p : Bool) (v x : B) :
    DifferentiableAt ℂ (gamma F a p v x) z := by
  have h : ∀ᶠ t in 𝓝 ((0 : L),z), ContDiffAt ℂ 2 F t :=
    hf.eventually (by simp)
  rw [gamma_function]
  exact tauRegular F (component a p v x) z
    (h.mono fun _ h' => h'.differentiableAt (by norm_num))

/-- Evaluation of dA + [A,A]/2 on two coordinate vectors. -/
def principalLocal (m : L × L → L) (a : B → B →L[ℝ] L)
    (p q : Bool) (x u v : B) : L :=
  delta p (component a q v) x u - delta q (component a p u) x v +
    algebraBracket m (component a p u x) (component a q v x)

/-- The expression Curvature11Local_eq and its two pure-type analogues. -/
def inducedLocal (F : L × V → V) (a : B → B →L[ℝ] L)
    (p q : Bool) (x : B) (z : V) (u v : B) : V :=
  delta p (fun t => gamma F a q v t z) x u -
    delta q (fun t => gamma F a p u t z) x v +
  (delta true (gamma F a q v x) z (gamma F a p u x z) -
    delta true (gamma F a p u x) z (gamma F a q v x z))

/-- The last two entries use the unconjugated model to store the
conjugate tangent coordinates, as in AssociatedBundle.Lifts. -/
structure Velocity (B V : Type u) where
  base : B
  vert : V
  baseBar : B
  vertBar : V

def conjugateVelocity (d : Velocity B V) : Velocity B V :=
  ⟨d.baseBar,d.vertBar,d.base,d.vert⟩

def actOnCoefficient (d : Velocity B V) (f : B → V → W) (x : B) (z : V) : W :=
  (delta true (fun t => f t z) x d.base + delta false (fun t => f t z) x d.baseBar) +
  (delta true (f x) z d.vert + delta false (f x) z d.vertBar)

/-- The complex extension of the coordinate Lie bracket. The conjugate
slots are differentiated in the conjugate direction. -/
def complexBracket (X Y : B → V → Velocity B V) (x : B) (z : V) : Velocity B V where
  base := actOnCoefficient (X x z) (fun t w => (Y t w).base) x z -
    actOnCoefficient (Y x z) (fun t w => (X t w).base) x z
  vert := actOnCoefficient (X x z) (fun t w => (Y t w).vert) x z -
    actOnCoefficient (Y x z) (fun t w => (X t w).vert) x z
  baseBar := actOnCoefficient (conjugateVelocity (X x z))
      (fun t w => (Y t w).baseBar) x z -
    actOnCoefficient (conjugateVelocity (Y x z))
      (fun t w => (X t w).baseBar) x z
  vertBar := actOnCoefficient (conjugateVelocity (X x z))
      (fun t w => (Y t w).vertBar) x z -
    actOnCoefficient (conjugateVelocity (Y x z))
      (fun t w => (X t w).vertBar) x z

def liftAt (F : L × V → V) (a : B → B →L[ℝ] L)
    (p : Bool) (u : B) (r : V) (x : B) (z : V) : Velocity B V :=
  ⟨if p then u else 0, gamma F a p u x z, if p then 0 else u, r⟩

/-- The conjugate vertical component of the connection lift is the
opposite-type coefficient of the real horizontal lift. -/
def fullLift (F : L × V → V) (a : B → B →L[ℝ] L)
    (p : Bool) (u x : B) (z : V) : Velocity B V :=
  liftAt F a p u (gamma F a (!p) u x z) x z

def liftCurvature (F : L × V → V) (a : B → B →L[ℝ] L)
    (p q : Bool) (x : B) (z : V) (u v : B) : V :=
  (complexBracket (fullLift F a p u) (fullLift F a q v) x z).vert

/-- Fiberwise holomorphicity removes both arbitrary conjugate vertical
components. This is the lifting condition in the curvature calculation. -/
theorem bracket_value [FiniteDimensional ℂ L] [FiniteDimensional ℂ V]
    {F : L × V → V} {z : V} (hf : ContDiffAt ℂ 2 F (0,z))
    (a : B → B →L[ℝ] L) (p q : Bool) (x u v : B) (r s : V) :
    actOnCoefficient (liftAt F a p u r x z) (gamma F a q v) x z -
      actOnCoefficient (liftAt F a q v s x z) (gamma F a p u) x z =
    inducedLocal F a p q x z u v := by
  have anti (i : Bool) (w : B) (t : V) : delta false (gamma F a i w x) z t = 0 :=
    (delta_holomorphic (gamma_regular hf a i w x) t).2
  have ev (i j : Bool) (b c : B) (t : V) :
      actOnCoefficient (liftAt F a i b t x z) (gamma F a j c) x z =
        delta i (fun y => gamma F a j c y z) x b +
        delta true (gamma F a j c x) z (gamma F a i b x z) := by
    cases i <;> simp [actOnCoefficient, liftAt, delta_zero, anti]
  rw [ev p q u v r, ev q p v u s]
  unfold inducedLocal
  abel

theorem liftCurvature_formula [FiniteDimensional ℂ L] [FiniteDimensional ℂ V]
    {F : L × V → V} {z : V} (hf : ContDiffAt ℂ 2 F (0,z))
    (a : B → B →L[ℝ] L) (p q : Bool) (x u v : B) :
    liftCurvature F a p q x z u v = inducedLocal F a p q x z u v := by
  exact bracket_value hf a p q x u v
    (gamma F a (!p) u x z) (gamma F a (!q) v x z)

/-- Multiplication by a complex scalar on the underlying real space. -/
def realScalar (U : Type u) [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedSpace ℂ U] [IsScalarTower ℝ ℂ U] (c : ℂ) : U →L[ℝ] U :=
  (c • ContinuousLinearMap.id ℂ U).restrictScalars ℝ

def antiTangent (T : B →L[ℝ] V) : B →L[ℝ] V :=
  (realScalar V ((2 : ℂ)⁻¹)).comp
    (T + (realScalar V Complex.I).comp (T.comp (realScalar B Complex.I)))

theorem antiTangent_I (T : B →L[ℝ] V) (v : B) :
    antiTangent T (Complex.I • v) = -(Complex.I • antiTangent T v) := by
  have h : T (Complex.I • v) + Complex.I • T (Complex.I • Complex.I • v) =
      -(Complex.I • (T v + Complex.I • T (Complex.I • v))) := by
    simp only [smul_add, smul_smul, Complex.I_mul_I, neg_one_smul, map_neg, smul_neg]
    abel
  change (2 : ℂ)⁻¹ • (T (Complex.I • v) + Complex.I • T (Complex.I • Complex.I • v)) =
    -(Complex.I • ((2 : ℂ)⁻¹ • (T v + Complex.I • T (Complex.I • v))))
  rw [h, smul_neg, smul_comm ((2 : ℂ)⁻¹) Complex.I]

/-- The graph map of the induced Dolbeault operator. -/
def graphMap (F : L × V → V) (a : B → B →L[ℝ] L) (x : B) (z : V) : B →L[ℝ] V :=
  antiTangent (((fderiv ℂ F (0,z)).restrictScalars ℝ).comp
    ((-(a x)).prod (0 : B →L[ℝ] V)))

theorem graph_value (F : L × V → V) (a : B → B →L[ℝ] L)
    (x : B) (z : V) (u : B) :
    graphMap F a x z u = gamma F a false u x z := by
  rfl

theorem graph_anti (F : L × V → V) (a : B → B →L[ℝ] L)
    (x : B) (z : V) (u : B) :
    graphMap F a x z (Complex.I • u) = -(Complex.I • graphMap F a x z u) := by
  unfold graphMap
  exact antiTangent_I _ _

variable {K : Type u} [NormedAddCommGroup K] [NormedSpace ℝ K]

theorem signed_eval_diff (F : L × V → V) {w : K → V} {b : K → L} {t : K}
    (dw : DifferentiableAt ℝ w t) (db : DifferentiableAt ℝ b t)
    (hf : ContDiffAt ℂ 2 F (0,w t)) :
    DifferentiableAt ℝ (fun r => fderiv ℂ F (0,w r) (-(b r),0)) t := by
  let H : V × L → V := fun y => fderiv ℂ F (0,y.1) (-y.2,0)
  let y : V × L := (w t,b t)
  have h₁ : DifferentiableAt ℂ (fun p : V × L => ((0 : L),p.1)) y :=
    (differentiableAt_const (0 : L)).prodMk differentiableAt_fst
  have hs : DifferentiableAt ℂ (fun p : V × L => p.2) y := differentiableAt_snd
  have h₂ : DifferentiableAt ℂ (fun p : V × L => (-p.2,(0 : V))) y :=
    hs.neg.prodMk (differentiableAt_const (0 : V))
  have d := (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have dh : DifferentiableAt ℂ H y := (d.comp y h₁).clm_apply h₂
  exact (dh.hasFDerivAt.restrictScalars ℝ).differentiableAt.comp t (dw.prodMk db)

theorem graph_joint (F : L × V → V) (a : B → B →L[ℝ] L)
    (s b : K → B) (w : K → V) (t : K)
    (ds : DifferentiableAt ℝ s t) (db : DifferentiableAt ℝ b t)
    (dw : DifferentiableAt ℝ w t) (da : DifferentiableAt ℝ a (s t))
    (hf : ContDiffAt ℂ 2 F (0,w t)) :
    DifferentiableAt ℝ (fun r => graphMap F a (s r) (w r) (b r)) t := by
  have d₁ : DifferentiableAt ℝ (fun r => a (s r) (b r)) t :=
    (da.comp t ds).clm_apply db
  have d₂ : DifferentiableAt ℝ (fun r => a (s r) (Complex.I • b r)) t :=
    (da.comp t ds).clm_apply (db.const_smul Complex.I)
  exact ((signed_eval_diff F dw d₁ hf).add
    ((signed_eval_diff F dw d₂ hf).const_smul Complex.I)).const_smul ((2 : ℂ)⁻¹)

abbrev FieldDiff (b : B → V → W) (x : B) (z : V) : Prop :=
  DifferentiableAt ℝ (fun p : B × V => b p.1 p.2) (x,z)

/-- Differentiating a graph section with variable base component gives
one additional term. It is precisely the graph of the derivative of
the conjugate base component. -/
theorem act_graph {F : L × V → V} {a : B → B →L[ℝ] L} {x : B} {z : V}
    (da : DifferentiableAt ℝ a x) (hf : ContDiffAt ℂ 2 F (0,z))
    (d : Velocity B V) (b : B → V → B) (db : FieldDiff b x z) :
    actOnCoefficient d (fun t w => graphMap F a t w (b t w)) x z =
      actOnCoefficient d (fun t w => graphMap F a t w (b x z)) x z +
      graphMap F a x z (actOnCoefficient (conjugateVelocity d) b x z) := by
  have dbx : DifferentiableAt ℝ (fun t => b t z) x := by
    have h : HasFDerivAt (fun t : B => (t,z))
        ((ContinuousLinearMap.id ℝ B).prod (0 : B →L[ℝ] V)) x :=
      (hasFDerivAt_id (𝕜 := ℝ) x).prodMk (hasFDerivAt_const z x)
    have dh := compAtImage db h rfl
    exact dh.differentiableAt
  have dbz : DifferentiableAt ℝ (b x) z := by
    have h : HasFDerivAt (fun t : V => (x,t))
        ((0 : V →L[ℝ] B).prod (ContinuousLinearMap.id ℝ V)) z :=
      (hasFDerivAt_const x z).prodMk (hasFDerivAt_id (𝕜 := ℝ) z)
    have dh := compAtImage db h rfl
    exact dh.differentiableAt
  have dx : DifferentiableAt ℝ
      (fun y : B × B => graphMap F a y.1 z y.2) (x,b x z) :=
    graph_joint (K := B × B) F a Prod.fst Prod.snd (fun _ => z) (x,b x z)
      differentiableAt_fst differentiableAt_snd (differentiableAt_const z) da hf
  have dz : DifferentiableAt ℝ
      (fun y : V × B => graphMap F a x y.1 y.2) (z,b x z) :=
    graph_joint (K := V × B) F a (fun _ => x) Prod.snd Prod.fst (z,b x z)
      (differentiableAt_const x) differentiableAt_snd differentiableAt_fst da hf
  have ex (p : Bool) (u : B) :
      delta p (fun t => graphMap F a t z (b t z)) x u =
        delta p (fun t => graphMap F a t z (b x z)) x u +
        graphMap F a x z (delta (!p) (fun t => b t z) x u) :=
    delta_vary (R := fun t => graphMap F a t z) (b := fun t => b t z)
      dx dbx (graph_anti F a x z) p u
  have ez (p : Bool) (v : V) :
      delta p (fun w => graphMap F a x w (b x w)) z v =
        delta p (fun w => graphMap F a x w (b x z)) z v +
        graphMap F a x z (delta (!p) (b x) z v) :=
    delta_vary (R := fun w => graphMap F a x w) (b := b x)
      dz dbz (graph_anti F a x z) p v
  dsimp only [actOnCoefficient, conjugateVelocity]
  rw [ex true, ex false, ez true, ez false]
  simp only [map_add, show (!true) = false from rfl, show (!false) = true from rfl]
  abel

/-- All sections of the inverse-image distribution have this graph
form, with freely varying conjugate vertical component. -/
def graphField (F : L × V → V) (a : B → B →L[ℝ] L)
    (b : B → V → B) (r : B → V → V) (x : B) (z : V) : Velocity B V :=
  ⟨0,graphMap F a x z (b x z),b x z,r x z⟩

def inDistribution (F : L × V → V) (a : B → B →L[ℝ] L)
    (x : B) (z : V) (d : Velocity B V) : Prop :=
  d.base = 0 ∧ d.vert = graphMap F a x z d.baseBar

/-- Frobenius for two arbitrary differentiable graph sections. The
terms containing derivatives of their base components cancel against
the graph of the conjugate base bracket. -/
theorem graph_bracket [FiniteDimensional ℂ L] [FiniteDimensional ℂ V]
    {F : L × V → V} {a : B → B →L[ℝ] L} {x : B} {z : V}
    (da : DifferentiableAt ℝ a x) (hf : ContDiffAt ℂ 2 F (0,z))
    (b c : B → V → B) (r s : B → V → V)
    (db : FieldDiff b x z) (dc : FieldDiff c x z) :
    inDistribution F a x z
      (complexBracket (graphField F a b r) (graphField F a c s) x z) ↔
    inducedLocal F a false false x z (b x z) (c x z) = 0 := by
  let X := graphField F a b r
  let Y := graphField F a c s
  have eb : (complexBracket X Y x z).base = 0 := by
    change actOnCoefficient (X x z) (fun _ _ => (0 : B)) x z -
      actOnCoefficient (Y x z) (fun _ _ => (0 : B)) x z = 0
    simp [actOnCoefficient, delta_const]
  have e : actOnCoefficient (X x z) (fun t w => graphMap F a t w (c x z)) x z -
      actOnCoefficient (Y x z) (fun t w => graphMap F a t w (b x z)) x z =
      inducedLocal F a false false x z (b x z) (c x z) :=
    bracket_value hf a false false x (b x z) (c x z) (r x z) (s x z)
  have ev : (complexBracket X Y x z).vert =
      inducedLocal F a false false x z (b x z) (c x z) +
        graphMap F a x z ((complexBracket X Y x z).baseBar) := by
    change actOnCoefficient (X x z) (fun t w => graphMap F a t w (c t w)) x z -
        actOnCoefficient (Y x z) (fun t w => graphMap F a t w (b t w)) x z =
      inducedLocal F a false false x z (b x z) (c x z) +
        graphMap F a x z
          (actOnCoefficient (conjugateVelocity (X x z)) c x z -
            actOnCoefficient (conjugateVelocity (Y x z)) b x z)
    rw [act_graph da hf (X x z) c dc, act_graph da hf (Y x z) b db, map_sub, ← e]
    abel
  change ((complexBracket X Y x z).base = 0 ∧
    (complexBracket X Y x z).vert = graphMap F a x z ((complexBracket X Y x z).baseBar)) ↔ _
  rw [eb, ev]
  simp

def Involutive (F : L × V → V) (a : B → B →L[ℝ] L) (x : B) (z : V) : Prop :=
  ∀ (b c : B → V → B) (r s : B → V → V),
    FieldDiff b x z → FieldDiff c x z → FieldDiff r x z → FieldDiff s x z →
    inDistribution F a x z
      (complexBracket (graphField F a b r) (graphField F a c s) x z)

theorem involutive_iff [FiniteDimensional ℂ L] [FiniteDimensional ℂ V]
    {F : L × V → V} {a : B → B →L[ℝ] L} {x : B} {z : V}
    (da : DifferentiableAt ℝ a x) (hf : ContDiffAt ℂ 2 F (0,z)) :
    Involutive F a x z ↔ ∀ u v : B, inducedLocal F a false false x z u v = 0 := by
  constructor
  · intro h u v
    let b : B → V → B := fun _ _ => u
    let c : B → V → B := fun _ _ => v
    let r : B → V → V := fun _ _ => 0
    have db : FieldDiff b x z := differentiableAt_const u
    have dc : FieldDiff c x z := differentiableAt_const v
    have dr : FieldDiff r x z := differentiableAt_const (0 : V)
    exact (graph_bracket da hf b c r r db dc).1 (h b c r r db dc dr dr)
  · intro h b c r s db dc _ _
    exact (graph_bracket da hf b c r s db dc).2 (h (b x z) (c x z))

end LocalCurvature

end NzLean.DifferentialGeometry.Lemma232
end
