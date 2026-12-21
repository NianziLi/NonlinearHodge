import NonlinearBKNMorphism.Geometry.ClassicalBundles.Principal

/-!
# From a principal connection to the exponential-frame calculation

For the left multiplication action on the group, the associated bundle
of paper I is the principal bundle itself. Its type components are computed
by the differential of the quotient map. We apply the preceding calculation
to these actual local coefficients.
-/

noncomputable section

open Filter
open scoped Topology
open NonlinearHodge.PaperGeometry NonlinearHodge.PaperGeometry.AssociatedHiggs
open NzLean.DifferentialGeometry.Lemma232 NzLean.ComplexGeometry.AssociatedBundle
open NonlinearBKNMorphism.Linearization

namespace NonlinearBKNMorphism.ClassicalBundles.Principal

universe u

variable {G S : ComplexManifold.{u}} [Group G.carrier]
  {P E : Type u} [NormedSpace ℝ S.model] [IsScalarTower ℝ ℂ S.model]
  [NormedSpace ℝ G.model] [IsScalarTower ℝ ℂ G.model]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace P] [ChartedSpace E P]
  (D : NzLean.ComplexGeometry.AssociatedBundle.Principal S G P E)

/-- The canonical associated bundle equivalence `[p,g] ↦ pg`. -/
def associatedGroup : Total D G ≃ P where
  toFun := Quotient.lift (fun x : P × G.carrier => D.right x.1 x.2) (by
    intro a b h
    change ∃ g : G.carrier, D.right a.1 g = b.1 ∧ g * b.2 = a.2 at h
    obtain ⟨g,hp,he⟩ := h
    rw [← hp, D.right_mul, he])
  invFun p := q D G p 1
  left_inv x := by
    induction x using Quotient.inductionOn with
    | _ y =>
      apply Quotient.sound
      refine ⟨y.2⁻¹, ?_, inv_mul_cancel _⟩
      change D.right (D.right y.1 y.2) y.2⁻¹ = y.1
      rw [D.right_mul, mul_inv_cancel, D.right_one]
  right_inv p := D.right_one p

theorem associatedGroup_over (x : Total D G) :
    D.proj (associatedGroup D x) = f D G x := by
  induction x using Quotient.inductionOn with
  | _ y => exact D.over y.1 y.2

/-- The preceding equivalence reads as the identity in each section frame. -/
theorem associatedGroup_coordinate (s : S.carrier) (i : Frame D s) (g : G.carrier) :
    i.coord (associatedGroup D (trivialize D G s i g).val) = g :=
  i.coord_sec s i.mem g

variable (A : PrincipalConnection D) (s : S.carrier) (i : Frame D s)

/-- The two vertical coefficients obtained from the actual quotient
differential of paper I. -/
def inducedCoefficient (p : Bool) (v : S.model) (z : G.model) : G.model :=
  if p then (inChart D G (induced10 D G A) s i 1 v z).1.2
  else (inChart D G (induced01 D G A) s i 1 v z).1.2

def formCoefficient (p : Bool) (v : S.model) : G.model :=
  splitC p (sectionForm D A s i v) (sectionForm D A s i (Complex.I • v))

variable (hg : LieGroupCharts G)
  (hline : ∀ a : G.model, ∀ᶠ t : ℂ in 𝓝 0, ∀ᶠ r : ℂ in 𝓝 0,
    (identityPatch G).back (r • a) * (identityPatch G).back (t • a) =
    (identityPatch G).back ((r + t) • a))

/-- In any identity chart the horizontal coefficient is the signed action. -/
theorem coefficient_tau (p : Bool) (v : S.model) :
    inducedCoefficient D A s i p v =ᶠ[𝓝 0]
      (fun z => tau (localAction G G 1) z (formCoefficient D A s i p v)) := by
  have ha : HolomorphicAction G G := D.holMul
  filter_upwards [(centeredTarget_open G 1).mem_nhds (zero_mem_centeredTarget G 1)]
    with z hz
  cases p
  · simp only [inducedCoefficient, Bool.false_eq_true, ↓reduceIte,
      localExpansion01 D G A ha s i 1 v z hz]
    rfl
  · simp only [inducedCoefficient, ↓reduceIte, localExpansion D G A ha s i 1 v z hz]
    rfl

theorem inducedCoefficient_germ (p : Bool) (v : S.model) :
    inducedCoefficient D A s i p v =ᶠ[𝓝 0]
      horizontal (ofGroup hg hline) (formCoefficient D A s i p v) :=
  coefficient_tau D A s i p v

omit [NormedSpace ℝ G.model] [IsScalarTower ℝ ℂ G.model] in
/-- Translation by the identity acts trivially on the fiber coordinate. -/
theorem fiberIdentity :
    (fun r => localAction G G 1 (r,0)) =ᶠ[𝓝 0] id := by
  filter_upwards [(centeredTarget_open G 1).mem_nhds (zero_mem_centeredTarget G 1)]
    with r hr
  change encode G 1 (decode G 1 r * decode G 1 0) = r
  rw [decode_zero, mul_one, encode_decode G hr]

/-- The section is zero in its own frame. Its covariant derivative is the
type projection of the pullback of the principal connection form. -/
theorem inducedFirstOrder (p : Bool) (v : S.model) :
    delta p (fun _ : S.model => (0 : G.model)) 0 v -
      inducedCoefficient D A s i p v 0 = formCoefficient D A s i p v := by
  have ha : HolomorphicAction G G := D.holMul
  have hd := (actionNear G G ha 1 0 (zero_mem_centeredTarget G 1)).self_of_nhds
  rw [delta_const, (coefficient_tau D A s i p v).eq_of_nhds,
    ← negative_slice _ _ _ hd, (fiberIdentity (G := G)).fderiv_eq, fderiv_id]
  simp

/-- Lemma `lem:pb_pullback_conn_compat` using `pullbackD` on the actual
coefficient of the horizontal lift. Base coordinates are centered at s.
The Christoffel tensor of the fiber frame is zero. -/
theorem inducedPullback (p : Bool) (v : S.model) (W : S.model → G.model) :
    pullbackD p 0 (fun y => inducedCoefficient D A s i p v y.2)
      (fun _ => 0) v W 0 =
      delta p W 0 v + (2 : ℂ)⁻¹ • bracket (ofGroup hg hline)
        (formCoefficient D A s i p v) (W 0) := by
  simp only [pullbackD, verticalD, Pi.zero_apply, zero_apply, add_zero]
  rw [(inducedCoefficient_germ D A s i hg hline p v).fderiv_eq, horizontal_derivative,
    sub_neg_eq_add]

/-- A right-invariant vertical coefficient in the section frame, expressed
by the derivative of right translation through the quotient chart. -/
def translatedField (a z : G.model) : G.model :=
  fderiv ℂ (fun r => fiberQ D G s i 1 (r,z)) 0 a

/-- Evaluation of the right-invariant Higgs field along its section. -/
theorem translatedFirstOrder (a : G.model) : translatedField D s i a 0 = a := by
  unfold translatedField
  rw [fiberQ_eq, (fiberIdentity (G := G)).fderiv_eq, fderiv_id]
  rfl

/-- Lemma `lem:pb_first_order` on both types in the section frame. -/
theorem firstOrderInFrame (v a) :
    -inducedCoefficient D A s i true v 0 = formCoefficient D A s i true v ∧
    -inducedCoefficient D A s i false v 0 = formCoefficient D A s i false v ∧
    translatedField D s i a 0 = a := by
  simpa only [delta_const, zero_sub] using
    And.intro (inducedFirstOrder D A s i true v)
      (And.intro (inducedFirstOrder D A s i false v) (translatedFirstOrder D s i a))

theorem inducedHiggsSection_iff (T : S.model → G.model) :
    (∀ v, -inducedCoefficient D A s i false v 0 = 0 ∧ translatedField D s i (T v) 0 = 0) ↔
      (∀ v, formCoefficient D A s i false v = 0 ∧ T v = 0) := by
  apply forall_congr'
  intro v
  rw [(firstOrderInFrame D A s i v (T v)).2.1, translatedFirstOrder]

theorem translatedField_germ (a : G.model) :
    translatedField D s i a =ᶠ[𝓝 0] invariant (ofGroup hg hline) a := by
  have ha : HolomorphicAction G G := D.holMul
  filter_upwards [(centeredTarget_open G 1).mem_nhds (zero_mem_centeredTarget G 1)]
    with z hz
  have hd := (actionNear G G ha 1 z hz).self_of_nhds
  have h := (hasFDerivAt_id (𝕜 := ℂ) (0 : G.model)).prodMk (hasFDerivAt_const z 0)
  have d : HasFDerivAt (fun r => localAction G G 1 (r,z)) _ 0 :=
    hd.hasFDerivAt.comp (f := fun r => (r,z)) 0 h
  unfold translatedField
  rw [fiberQ_eq, d.fderiv]
  rfl

/-- Lemma `lem:pb_lin_higgs` in the same frame as the connection. -/
theorem translatedLinearHiggs (a b : G.model) :
    linearHiggs 0 (fun y : S.model × G.model => translatedField D s i a y.2)
      (fun _ => 0) 0 b =
        (2 : ℂ)⁻¹ • bracket (ofGroup hg hline) a b := by
  simp only [linearHiggs_apply, verticalD, Pi.zero_apply, zero_apply, add_zero]
  rw [(translatedField_germ D s i hg hline a).fderiv_eq, derivative_invariant]

end NonlinearBKNMorphism.ClassicalBundles.Principal
