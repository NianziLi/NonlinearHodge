import NonlinearBKNMorphism.Geometry.HiggsBundles.PrincipalHiggsAction

noncomputable section
open Filter
open scoped Topology Manifold ContDiff
open NonlinearHodge.PaperGeometry
open NzLean.ComplexGeometry.AssociatedBundle
open NzLean.DifferentialGeometry.Lemma232
set_option synthInstance.maxHeartbeats 250000
set_option maxHeartbeats 2700000
namespace NzLean.NonlinearHarmonicMetrics.Lemma54
universe u

section Wirtinger

variable {B L : Type u}
  [NormedAddCommGroup L] [NormedSpace ℂ L]

lemma coeff_add (a b c d : L) :
    coeff01 (a + b) (c + d) = coeff01 a c + coeff01 b d :=
  splitC_add false a b c d

lemma coeff_linear (J : L →L[ℂ] L) (a b : L) :
    coeff01 (J a) (J b) = J (coeff01 a b) :=
  splitC_map J.toLinearMap false a b

lemma coeff_vertical (a : L) : coeff01 a (-(Complex.I • a)) = a := by
  unfold coeff01
  rw [smul_neg, smul_smul, Complex.I_mul_I, neg_one_smul, neg_neg,
    ← two_smul ℂ a, inv_smul_smul₀ (two_ne_zero : (2 : ℂ) ≠ 0)]

lemma coeff_interchange (a b c d : L) :
    coeff01 (coeff01 a b) (coeff01 c d) =
      coeff01 (coeff01 a c) (coeff01 b d) := by
  unfold coeff01
  simp only [smul_add, smul_smul, mul_comm Complex.I ((2 : ℂ)⁻¹)]
  abel

variable [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedSpace ℂ B]
  [NormedSpace ℝ L]

/-- The normalization of delta false from Lemma 2.32 reduces to
coeff01 of Lemma 2.30. -/
lemma delta_normalization (f : B → L) (x u : B) :
    delta false f x u = (2 : ℂ)⁻¹ •
      (fderiv ℝ f x u + Complex.I • fderiv ℝ f x (Complex.I • u)) := rfl

lemma delta_zero_direction (f : B → L) (x : B) :
    delta false f x 0 = 0 := by
  rw [delta_normalization]
  simp

/-- Apply the complexified real differential to a vector with
antiholomorphic base component u and holomorphic vertical component a. -/
def along (F : B × L → L) (p : B × L) (u : B) (a : L) : L :=
  coeff01 (fderiv ℝ F p (u,a))
    (fderiv ℝ F p (Complex.I • u, -(Complex.I • a)))

def overBase (K : B × L → L) (p : B × L) : B × L := (p.1,K p)

def pushed (K : B × L → L) (u : B) (F : B × L → L) (p : B × L) : L :=
  along K p u (F p)

/-- The first-order coordinate change of a lifted vector field under
(x,z) ↦ (x,K(x,z)). A vertical field has zero base argument. -/
def Carries (K : B × L → L) (u : B) (F F' : B × L → L) : Prop :=
  (F' ∘ overBase K) =ᶠ[𝓝 (0 : B × L)] pushed K u F

/-- The vertical component of the commutator of two such lifts. -/
def liftBracket (u v : B) (F H : B × L → L) : L :=
  along H 0 u (F 0) - along F 0 v (H 0)

lemma carries_center {K F F' : B × L → L} {u : B}
    (h0 : K 0 = 0) (h : Carries K u F F') :
    F' 0 = along K 0 u (F 0) := by
  unfold Carries at h
  have e := h.eq_of_nhds
  change F' ((0 : B), K 0) = along K 0 u (F 0) at e
  rw [h0] at e
  exact e

omit [NormedSpace ℂ B] [NormedSpace ℂ L] in
lemma evaluation_derivative {M : B × L → (B × L →L[ℝ] L)}
    {p : B × L → B × L} {p' : B × L →L[ℝ] B × L}
    (dM : DifferentiableAt ℝ M 0) (dp : HasFDerivAt p p' 0) (r : B × L) :
    fderiv ℝ (fun x => M x (p x)) 0 r =
      fderiv ℝ M 0 r (p 0) + M 0 (p' r) := by
  have e := DFunLike.congr_fun (dM.hasFDerivAt.clm_apply dp).fderiv r
  exact e.trans (add_comm _ _)

variable [IsScalarTower ℝ ℂ L]

omit [NormedSpace ℂ B] in
lemma vertical_derivative {F : B × L → L}
    (dF : DifferentiableAt ℝ F 0)
    (vF : DifferentiableAt ℂ (fun z : L => F (0,z)) 0) (a : L) :
    fderiv ℝ F 0 (0,a) = fderiv ℂ (fun z : L => F (0,z)) 0 a := by
  let j : L →L[ℝ] B × L := ContinuousLinearMap.inr ℝ B L
  have dj := compAtImage dF j.hasFDerivAt (map_zero j)
  have e : fderiv ℝ (F ∘ j) 0 =
      (fderiv ℂ (fun z : L => F (0,z)) 0).restrictScalars ℝ :=
    (vF.hasFDerivAt.restrictScalars ℝ).fderiv
  exact DFunLike.congr_fun (dj.fderiv.symm.trans e) a

omit [NormedSpace ℂ B] in
lemma derivative_pair {F : B × L → L}
    (dF : DifferentiableAt ℝ F 0)
    (vF : DifferentiableAt ℂ (fun z : L => F (0,z)) 0) (u : B) (a : L) :
    fderiv ℝ F 0 (u,a) =
      fderiv ℝ (fun x : B => F (x,0)) 0 u +
        fderiv ℂ (fun z : L => F (0,z)) 0 a := by
  let j : B →L[ℝ] B × L := ContinuousLinearMap.inl ℝ B L
  have dj := compAtImage dF j.hasFDerivAt (map_zero j)
  have left : fderiv ℝ F 0 (u,0) =
      fderiv ℝ (fun x : B => F (x,0)) 0 u :=
    DFunLike.congr_fun dj.fderiv.symm u
  have e : (u,a) = (u,(0 : L)) + ((0 : B),a) := by simp
  rw [e, map_add, left, vertical_derivative dF vF a]

lemma coefficient_pair {F : B × L → L}
    (dF : DifferentiableAt ℝ F 0)
    (vF : DifferentiableAt ℂ (fun z : L => F (0,z)) 0)
    (u : B) (a b : L) :
    coeff01 (fderiv ℝ F 0 (u,a)) (fderiv ℝ F 0 (Complex.I • u,b)) =
      delta false (fun x : B => F (x,0)) 0 u +
        fderiv ℂ (fun z : L => F (0,z)) 0 (coeff01 a b) := by
  rw [derivative_pair dF vF u a, derivative_pair dF vF (Complex.I • u) b,
    coeff_add, coeff_linear]
  rfl

lemma along_formula {F : B × L → L}
    (dF : DifferentiableAt ℝ F 0)
    (vF : DifferentiableAt ℂ (fun z : L => F (0,z)) 0)
    (u : B) (a : L) :
    along F 0 u a = delta false (fun x : B => F (x,0)) 0 u +
      fderiv ℂ (fun z : L => F (0,z)) 0 a := by
  unfold along
  rw [coefficient_pair dF vF, coeff_vertical]

lemma liftBracket_formula {F H : B × L → L}
    (dF : DifferentiableAt ℝ F 0) (dH : DifferentiableAt ℝ H 0)
    (vF : DifferentiableAt ℂ (fun z : L => F (0,z)) 0)
    (vH : DifferentiableAt ℂ (fun z : L => H (0,z)) 0) (u v : B) :
    liftBracket u v F H =
      delta false (fun x : B => H (x,0)) 0 u -
        delta false (fun x : B => F (x,0)) 0 v +
      fieldBracket (fun z : L => F (0,z)) (fun z : L => H (0,z)) 0 := by
  unfold liftBracket
  rw [along_formula dH vH, along_formula dF vF]
  unfold fieldBracket
  have e (a b c d : L) : a + b - (c + d) = a - c + (b - d) := by abel
  exact e _ _ _ _

lemma along_chain {K H : B × L → L}
    (h0 : K 0 = 0) (dK : DifferentiableAt ℝ K 0)
    (dH : DifferentiableAt ℝ H 0)
    (vH : DifferentiableAt ℂ (fun z : L => H (0,z)) 0)
    (u : B) (a : L) :
    along (H ∘ overBase K) 0 u a = along H 0 u (along K 0 u a) := by
  have e0 : overBase K 0 = 0 := by
    change ((0 : B),K 0) = ((0 : B),(0 : L))
    rw [h0]
  have db : HasFDerivAt (overBase K)
      ((ContinuousLinearMap.fst ℝ B L).prod (fderiv ℝ K 0)) 0 :=
    (ContinuousLinearMap.fst ℝ B L).hasFDerivAt.prodMk dK.hasFDerivAt
  have dc := compAtImage dH db e0
  rw [along_formula dH vH]
  unfold along
  rw [dc.fderiv]
  exact coefficient_pair dH vH u (fderiv ℝ K 0 (u,a))
    (fderiv ℝ K 0 (Complex.I • u,-(Complex.I • a)))

omit [NormedSpace ℂ B] in
lemma coeff_derivative {F H : B × L → L}
    (dF : DifferentiableAt ℝ F 0) (dH : DifferentiableAt ℝ H 0)
    (r : B × L) :
    fderiv ℝ (fun p => coeff01 (F p) (H p)) 0 r =
      coeff01 (fderiv ℝ F 0 r) (fderiv ℝ H 0 r) := by
  let m : L × L →L[ℂ] L := (2 : ℂ)⁻¹ •
    (ContinuousLinearMap.fst ℂ L L + Complex.I • ContinuousLinearMap.snd ℂ L L)
  let n : L × L →L[ℝ] L := m.restrictScalars ℝ
  have e := (n.hasFDerivAt.comp (0 : B × L)
    (dF.hasFDerivAt.prodMk dH.hasFDerivAt)).fderiv
  exact DFunLike.congr_fun e r

/-- Differentiating the pushed coefficient produces one Hessian term
and the vertical differential applied to the derivative of the field. -/
lemma pushed_derivative {K H : B × L → L} {J : L →L[ℂ] L}
    (dK : DifferentiableAt ℝ (fderiv ℝ K) 0)
    (hJ : ∀ a : L, fderiv ℝ K 0 (0,a) = J a)
    (dH : DifferentiableAt ℝ H 0) (v : B) (r : B × L) :
    fderiv ℝ (pushed K v H) 0 r =
      coeff01 (fderiv ℝ (fderiv ℝ K) 0 r (v,H 0))
        (fderiv ℝ (fderiv ℝ K) 0 r (Complex.I • v,-(Complex.I • H 0))) +
      J (fderiv ℝ H 0 r) := by
  let m : L →L[ℝ] L :=
    (-(Complex.I • ContinuousLinearMap.id ℂ L)).restrictScalars ℝ
  have dc (w : B) : HasFDerivAt (fun _ : B × L => w)
      (0 : B × L →L[ℝ] B) 0 := by
    apply hasFDerivAt_const
  have d₁ := (dc v).prodMk dH.hasFDerivAt
  have d₂ := (dc (Complex.I • v)).prodMk (m.hasFDerivAt.comp 0 dH.hasFDerivAt)
  have e := coeff_derivative (dK.hasFDerivAt.clm_apply d₁).differentiableAt
    (dK.hasFDerivAt.clm_apply d₂).differentiableAt r
  refine e.trans ?_
  rw [evaluation_derivative dK d₁ r, evaluation_derivative dK d₂ r]
  change coeff01
    (fderiv ℝ (fderiv ℝ K) 0 r (v,H 0) + fderiv ℝ K 0 (0,fderiv ℝ H 0 r))
    (fderiv ℝ (fderiv ℝ K) 0 r (Complex.I • v,-(Complex.I • H 0)) +
      fderiv ℝ K 0 (0,-(Complex.I • fderiv ℝ H 0 r))) = _
  rw [hJ, hJ, coeff_add, coeff_linear, coeff_vertical]

def secondTerm (K : B × L → L) (u : B) (a : L) (v : B) (b : L) : L :=
  let T := fderiv ℝ (fderiv ℝ K) 0
  coeff01
    (coeff01 (T (u,a) (v,b)) (T (u,a) (Complex.I • v,-(Complex.I • b))))
    (coeff01 (T (Complex.I • u,-(Complex.I • a)) (v,b))
      (T (Complex.I • u,-(Complex.I • a)) (Complex.I • v,-(Complex.I • b))))

omit [IsScalarTower ℝ ℂ L] in
lemma secondTerm_symm {K : B × L → L} (hK : ContDiffAt ℝ 2 K 0)
    (u : B) (a : L) (v : B) (b : L) :
    secondTerm K u a v b = secondTerm K v b u a := by
  have h : ∀ p q : B × L, fderiv ℝ (fderiv ℝ K) 0 p q =
      fderiv ℝ (fderiv ℝ K) 0 q p :=
    hK.isSymmSndFDerivAt (by simp)
  dsimp only [secondTerm]
  rw [h (u,a) (v,b), h (u,a) (Complex.I • v,-(Complex.I • b)),
    h (Complex.I • u,-(Complex.I • a)) (v,b),
    h (Complex.I • u,-(Complex.I • a)) (Complex.I • v,-(Complex.I • b))]
  exact coeff_interchange _ _ _ _

lemma along_pushed {K H : B × L → L} {J : L →L[ℂ] L}
    (dK : DifferentiableAt ℝ (fderiv ℝ K) 0)
    (hJ : ∀ a : L, fderiv ℝ K 0 (0,a) = J a)
    (dH : DifferentiableAt ℝ H 0) (u : B) (a : L) (v : B) :
    along (pushed K v H) 0 u a =
      secondTerm K u a v (H 0) + J (along H 0 u a) := by
  change coeff01 (fderiv ℝ (pushed K v H) 0 (u,a))
    (fderiv ℝ (pushed K v H) 0 (Complex.I • u,-(Complex.I • a))) = _
  rw [pushed_derivative dK hJ dH v (u,a),
    pushed_derivative dK hJ dH v (Complex.I • u,-(Complex.I • a)),
    coeff_add, coeff_linear]
  rfl

/-- Naturality of the commutator. The Hessian terms cancel by
symmetry, including when one or both fields are purely vertical. -/
lemma liftBracket_change {K F H F' H' : B × L → L} {J : L →L[ℂ] L}
    {u v : B} (h0 : K 0 = 0) (hK : ContDiffAt ℝ 2 K 0)
    (hJ : ∀ a : L, fderiv ℝ K 0 (0,a) = J a)
    (cf : Carries K u F F') (ch : Carries K v H H')
    (df : DifferentiableAt ℝ F 0) (dh : DifferentiableAt ℝ H 0)
    (df' : DifferentiableAt ℝ F' 0) (dh' : DifferentiableAt ℝ H' 0)
    (vf' : DifferentiableAt ℂ (fun z : L => F' (0,z)) 0)
    (vh' : DifferentiableAt ℂ (fun z : L => H' (0,z)) 0) :
    liftBracket u v F' H' = J (liftBracket u v F H) := by
  have dk := hK.differentiableAt (by decide)
  have d₂ : ContDiffAt ℝ 1 (fderiv ℝ K) 0 := hK.fderiv_right (by decide)
  have dd := d₂.differentiableAt (by decide)
  have step {s t : B} {A A' D D' : B × L → L}
      (ca : Carries K s A A') (cd : Carries K t D D')
      (d : DifferentiableAt ℝ D 0) (d' : DifferentiableAt ℝ D' 0)
      (vd' : DifferentiableAt ℂ (fun z : L => D' (0,z)) 0) :
      along D' 0 s (A' 0) =
        secondTerm K s (A 0) t (D 0) + J (along D 0 s (A 0)) := by
    have e : fderiv ℝ (D' ∘ overBase K) 0 = fderiv ℝ (pushed K t D) 0 := by
      unfold Carries at cd
      exact cd.fderiv_eq
    rw [carries_center h0 ca, ← along_chain h0 dk d' vd']
    calc
      _ = along (pushed K t D) 0 s (A 0) := by
        unfold along
        rw [e]
      _ = _ := along_pushed dd hJ d s (A 0) t
  unfold liftBracket
  rw [step cf ch dh dh' vh', step ch cf df df' vf',
    secondTerm_symm hK u (F 0) v (H 0), map_sub]
  abel

end Wirtinger

section PrincipalFormula

variable (S G : ComplexManifold.{u}) [Group G.carrier]
  [NormedSpace ℝ S.model] [IsScalarTower ℝ ℂ S.model]
  [NormedSpace ℝ G.model] [IsScalarTower ℝ ℂ G.model]

def principalPair (u v : S.model) (f g : S.model → G.model) : G.model :=
  delta false g 0 u - delta false f 0 v + algebraBracket (unitProduct G) (f 0) (g 0)

/-- The sign convention is F_A^(0,2) = -F_dbar^(0,2). -/
def principal02 (B : S.model → S.model → G.model) (u v : S.model) : G.model :=
  delta false (B v) 0 u - delta false (B u) 0 v +
    algebraBracket (unitProduct G) (B u 0) (B v 0)

def principal11 (B T : S.model → S.model → G.model) (u v : S.model) : G.model :=
  -(delta false (T u) 0 v + algebraBracket (unitProduct G) (B v 0) (T u 0))

/-- Evaluation on two real tangent vectors includes both exterior
orders of the mixed coefficient and half the alternating bracket. -/
def principalValue (B T : S.model → S.model → G.model) (u v : S.model) : G.model :=
  principal02 S G B u v + (principal11 S G B T u v - principal11 S G B T v u) +
    (2 : ℂ)⁻¹ • (algebraBracket (unitProduct G) (T u 0) (T v 0) -
      algebraBracket (unitProduct G) (T v 0) (T u 0))

end PrincipalFormula

lemma half_exterior (G : ComplexManifold.{u}) [Group G.carrier]
    (a b : G.model) :
    (2 : ℂ)⁻¹ • (algebraBracket (unitProduct G) a b -
        algebraBracket (unitProduct G) b a) =
      algebraBracket (unitProduct G) a b := by
  have e : algebraBracket (unitProduct G) a b - algebraBracket (unitProduct G) b a =
      (2 : ℂ) • algebraBracket (unitProduct G) a b := by
    rw [two_smul]
    unfold algebraBracket fieldBracket
    abel
  rw [e, inv_smul_smul₀ (two_ne_zero : (2 : ℂ) ≠ 0)]

abbrev FiberCoefficients (S Y : ComplexManifold.{u}) :=
  S.model → S.model → Y.model → Y.model

end NzLean.NonlinearHarmonicMetrics.Lemma54
end
