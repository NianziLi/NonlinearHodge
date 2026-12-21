import NonlinearBKNMorphism.Geometry.Correspondence.CouplingClosed

/-!
# The comoment of curvature as a two-form along the projection

Membership of the Ehresmann curvature fields in the domain of the comoment
suffices for constructing the curvature potential. We prove its bilinearity
on the entire fiber, then use the chart change rule for the actual curvature
bracket to identify it in all base coordinates.
-/

noncomputable section
namespace NonlinearBKNMorphism.Graphs.Hamiltonian

open Coupling Sections Bochner SmoothMorphism VectorField
open scoped Manifold ContDiff Topology
open NzLean.DifferentialGeometry.Bundle214 NzLean.ComplexGeometry.Definition21
open NzLean.RelativelyKahlerFibrations.Definition42
open Coupling.Global Filter Set

universe u v w z

variable {B V : Type u} {X : Type v} {S : Type w} {Y : Type z}
  [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedSpace ℂ B]
  [IsScalarTower ℝ ℂ B] [FiniteDimensional ℂ B]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace (B × V) X] [IsManifold 𝓘(ℝ, B × V) ∞ X]
  [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  [ChartedSpace B S] [IsManifold 𝓘(ℂ,B) 1 S]
  [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y]
  [ChartedSpace V Y] [IsManifold 𝓘(ℝ,V) ∞ Y]
  {P : ComplexFiberBundleOver B V X S Y}

variable {g : FiberwiseKahlerMetric P} {H : RealConnection B V P.f}
    {m : FiberComoment B V P.f}

/-- It suffices to test the chart centered at each fiber. -/
def CurvatureInDomain (H : RealConnection B V P.f) (m : FiberComoment B V P.f) : Prop :=
  ∀ s a b, FiberComoment.along P.f (curvatureAxis H s a b) s ∈ m.space s

namespace CurvatureInDomain

variable (h : CurvatureInDomain H m)
local notation "IX" => 𝓘(ℝ,B × V)

def field (s : S) (a b : B) : m.space s :=
  ⟨FiberComoment.along P.f (curvatureAxis H s (axisCoord s a) (axisCoord s b)) s,
    h s _ _⟩

private def axis (H : RealConnection B V P.f) (s : S) :
    B →ₗ[ℝ] ((x : X) → TangentSpace IX x) where
  toFun a := horizontalAxis H s (axisCoord s a)
  map_add' a b := by
    funext x
    simp only [axisCoord,horizontalAxis,baseAxis,map_add,Pi.add_apply]
  map_smul' c a := by
    funext x
    simp only [axisCoord,horizontalAxis,baseAxis,map_smul,Pi.smul_apply,RingHom.id_apply]

private theorem axis_diff (H : RealConnection B V P.f) (s : S) (a : B)
    (x : {x : X // P.f x = s}) : MDifferentiableAt IX (ModelWithCorners.prod IX IX)
      (fun y => (⟨y,axis H s a y⟩ : TangentBundle IX X)) x.val := by
  let _ := realBaseSmooth B S
  have hx : P.f x.val ∈ (chartAt B s).source := by rw [x.property]; exact mem_chart_source _ _
  exact (horizontal_smooth (P := P) (K := H) hx (axisCoord s a)).mdifferentiableAt (by simp)

/-- Tensoriality in the two base directions, with values in the given
space of fields on a fiber. -/
def tensor (s : S) : B →ₗ[ℝ] B →ₗ[ℝ] m.space s :=
  letI : FiniteDimensional ℝ B := FiniteDimensional.trans ℝ ℂ B
  letI := FiniteDimensional.completeSpace ℝ (B × V)
  LinearMap.mk₂ ℝ (h.field s)
    (by
      intro a b c
      apply Subtype.ext
      funext x
      change mlieBracket IX (axis H s (a+b)) (axis H s c) x.val = _
      rw [map_add]
      exact mlieBracket_add_left (axis_diff H s a x) (axis_diff H s b x))
    (by
      intro r a b
      apply Subtype.ext
      funext x
      change mlieBracket IX (axis H s (r • a)) (axis H s b) x.val = _
      rw [map_smul]
      exact mlieBracket_const_smul_left (axis_diff H s a x))
    (by
      intro a b c
      apply Subtype.ext
      funext x
      change mlieBracket IX (axis H s a) (axis H s (b+c)) x.val = _
      rw [map_add]
      exact mlieBracket_add_right (axis_diff H s b x) (axis_diff H s c x))
    (by
      intro r a b
      apply Subtype.ext
      funext x
      change mlieBracket IX (axis H s a) (axis H s (r • b)) x.val = _
      rw [map_smul]
      exact mlieBracket_const_smul_right (axis_diff H s b x))

theorem tensor_alt (s : S) (a : B) : h.tensor s a a = 0 := by
  apply Subtype.ext
  funext x
  change mlieBracket IX (axis H s a) (axis H s a) x.val = 0
  rw [mlieBracket_self]
  rfl

local instance realDimension : FiniteDimensional ℝ B := FiniteDimensional.trans ℝ ℂ B

private def pair (x : X) : B →ₗ[ℝ] B →ₗ[ℝ] ℝ :=
  ((m.μ x).compRight ℝ).comp (h.tensor (P.f x))

/-- The actual curvature potential, evaluated by the comoment after
restriction of curvature to the entire fiber. -/
def form (x : X) : Coupling.TwoForm B :=
  alternating (h.pair x) (by
    intro a
    change m.μ x (h.tensor (P.f x) a a) = 0
    rw [tensor_alt,map_zero])

theorem field_eq (r : S) (a b : B) (s : S) (hs : s ∈ (chartAt B r).source) :
    (h.field s (baseAxis r a s) (baseAxis r b s)).val =
      FiberComoment.along P.f (curvatureAxis H r a b) s := by
  funext y
  have hc := curvature_axis_change H r y.val (by rw [y.property]; exact hs) a b
  rw [y.property] at hc
  exact hc.symm

theorem represents : m.Represents H h.form := by
  intro r a b x hx
  let A := h.field (P.f x) (baseAxis r a (P.f x)) (baseAxis r b (P.f x))
  have he := h.field_eq r a b (P.f x) hx
  have hm : FiberComoment.along P.f (curvatureAxis H r a b) (P.f x) ∈ m.space (P.f x) :=
    he ▸ A.property
  refine ⟨hm,?_⟩
  rw [coefficients,eval_comp,FiberComoment.value_eq _ _ hm]
  exact congrArg (m.μ x) (show A = ⟨_,hm⟩ from Subtype.ext he)

omit [T2Space S] [SecondCountableTopology S] in
private theorem axis_center (s : S) (a : B) :
    baseAxis s (axisCoord s a) s = a := by
  let _ := realBaseSmooth B S
  have e := anchor_at (chartAt B s) s (mem_chart_source _ _)
    contMDiffOn_chart contMDiffOn_chart_symm
  exact DFunLike.congr_fun e a

theorem unique {M : X → Coupling.TwoForm B} (rep : m.Represents H M) : M = h.form := by
  funext x
  apply two_ext
  intro a b
  have h₀ := (rep (P.f x) (axisCoord (P.f x) a) (axisCoord (P.f x) b) x
    (mem_chart_source _ _)).2.trans
    (h.represents _ _ _ x (mem_chart_source _ _)).2.symm
  rw [coefficients,eval_comp,coefficients,eval_comp] at h₀
  change M x ![baseAxis (P.f x) (axisCoord (P.f x) a) (P.f x),
    baseAxis (P.f x) (axisCoord (P.f x) b) (P.f x)] =
    h.form x ![baseAxis (P.f x) (axisCoord (P.f x) a) (P.f x),
      baseAxis (P.f x) (axisCoord (P.f x) b) (P.f x)] at h₀
  rwa [axis_center,axis_center] at h₀

theorem iff_existsUnique : CurvatureInDomain H m ↔ ∃! M, m.Represents H M := by
  constructor
  · exact fun h => ⟨h.form,h.represents,fun _ rep => h.unique rep⟩
  · rintro ⟨M,rep,-⟩ s a b
    obtain ⟨x,rfl⟩ := P.surjective s
    exact (rep (P.f x) a b x (mem_chart_source _ _)).1

theorem smooth (law : RelativeLaw g m) :
    Subfibrations.SmoothTwo (couplingTwo g H h.form) :=
  couplingTwo_smooth h.represents law

theorem closed (pres : PreservesFiberForm g H) (law : RelativeLaw g m) (par : m.Parallel H) :
    Subfibrations.ClosedTwo (couplingTwo g H h.form) :=
  couplingTwo_closed pres h.represents law par

variable {Ω : Subfibrations.TwoForm (B × V) X}

/-- Form-level version of the minimal coupling equation. It suffices
to compare the two horizontal blocks. -/
theorem difference_iff (ind : Induces g H (fun x => bilinear (val Ω x)))
    (ζ : Subfibrations.TwoForm B S) :
    Ω - couplingTwo g H h.form = Subfibrations.pullTwo (B × V) P.f ζ ↔
      ∀ x a b, val Ω x ![H.lift x a,H.lift x b] + h.form x ![a,b] =
        val ζ (P.f x) ![a,b] := by
  let W := couplingTwo g H h.form
  have hW := couplingTwo_induces g H h.form
  have hh : Global.Horizontal B P.f (Ω - W) := horizontal_difference
    (fun x b => ⟨H.lift x b,H.right x b,fun v hv =>
      ⟨hW.orthogonal x b ⟨v,hv⟩,ind.orthogonal x b ⟨v,hv⟩⟩⟩)
    (fun x u v hu hv => (hW.restricts x ⟨u,hu⟩ ⟨v,hv⟩).trans
      (ind.restricts x ⟨u,hu⟩ ⟨v,hv⟩).symm)
  have hor (x : X) (a b : B) :
      val (Ω - W) x ![H.lift x a,H.lift x b] =
        val Ω x ![H.lift x a,H.lift x b] + h.form x ![a,b] := by
    exact (congrArg (fun r : ℝ => val Ω x ![H.lift x a,H.lift x b] - r)
      (couplingTwo_horizontal g H h.form x a b)).trans (sub_neg_eq_add _ _)
  constructor
  · intro eq x a b
    have h₁ := congrArg (fun U : Subfibrations.TwoForm (B × V) X =>
      val U x ![H.lift x a,H.lift x b]) eq
    exact (hor x a b).symm.trans (h₁.trans ((val_pull P.f ζ x
      (show B × V from H.lift x a) (show B × V from H.lift x b)).trans
      (congrArg₂ (fun u v => val ζ (P.f x) ![u,v]) (H.right x a) (H.right x b))))
  · intro eq
    funext x
    apply two_ext (A := B × V)
    intro a b
    let u := D (B × V) B P.f x a
    let v := D (B × V) B P.f x b
    have hu : D (B × V) B P.f x a = D (B × V) B P.f x (H.lift x u) := (H.right x u).symm
    have hv : D (B × V) B P.f x b = D (B × V) B P.f x (H.lift x v) := (H.right x v).symm
    exact (horizontal_congr hh hu hv).trans ((hor x u v).trans
      ((eq x u v).trans (val_pull P.f ζ x a b).symm))

/-- For connected fibers every closed inducing extension differs from
the canonical coupling form by a unique closed form from the base. -/
theorem unique_correction [ConnectedSpace Y] (pres : PreservesFiberForm g H)
    (law : RelativeLaw g m) (par : m.Parallel H)
    (ind : Induces g H (fun x => bilinear (val Ω x)))
    (hs : Subfibrations.SmoothTwo Ω) (hc : Subfibrations.ClosedTwo Ω) :
    ∃! ζ : Subfibrations.TwoForm B S, Subfibrations.SmoothTwo ζ ∧
      Subfibrations.ClosedTwo ζ ∧ Ω - couplingTwo g H h.form =
        Subfibrations.pullTwo (B × V) P.f ζ := by
  let _ := realBaseSmooth B S
  have hW := couplingTwo_induces g H h.form
  exact bundle_same_connection P (h.smooth law) hs (h.closed pres law par) hc
    (fun x b => ⟨H.lift x b,H.right x b,fun v hv =>
      ⟨hW.orthogonal x b ⟨v,hv⟩,ind.orthogonal x b ⟨v,hv⟩⟩⟩)
    (fun x u v hu hv => (hW.restricts x ⟨u,hu⟩ ⟨v,hv⟩).trans
      (ind.restricts x ⟨u,hu⟩ ⟨v,hv⟩).symm)

end CurvatureInDomain

end NonlinearBKNMorphism.Graphs.Hamiltonian
