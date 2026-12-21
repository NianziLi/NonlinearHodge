import NonlinearBKNMorphism.Geometry.Correspondence.MixedCoordinates
import NonlinearBKNMorphism.Geometry.Correspondence.RotatedFields

/-!
# Holomorphicity of the transported vertical fields

The mixed equation is precisely the horizontal part of the Cauchy–Riemann
equation. The vertical part comes from holomorphicity on each fiber.
-/

noncomputable section
namespace NonlinearBKNMorphism.Graphs.Hamiltonian.CoordinatePair

open Coupling LocalField TopologicalSpace VectorField Filter RotatedFields
open scoped Topology

universe u v
variable {B F : Type u} [NormedAddCommGroup B] [NormedSpace ℂ B] [FiniteDimensional ℂ B]
    [NormedAddCommGroup F] [NormedSpace ℂ F] {U : Opens (B × F)} {ι : Type v}
    (d : CoordinatePair U ι) {t : B × F}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E]
    [IsScalarTower ℝ ℂ E] {q : B × F → E}

def overField (a : B) (w : B × F → F) (y : B × F) : B × F := (a,w y)

omit [FiniteDimensional ℂ B] in
theorem over_diff (a : B) {w : B × F → F} (h : DifferentiableAt ℝ w t) :
    DifferentiableAt ℝ (overField a w) t :=
  (differentiableAt_const a).prodMk h

omit [FiniteDimensional ℂ B] in
theorem over_deriv (a : B) {w : B × F → F} (h : DifferentiableAt ℝ w t) (v : B × F) :
    fderiv ℝ (overField a w) t v = (0,fderiv ℝ w t v) := by
  have e := ((hasFDerivAt_const a t (𝕜 := ℝ)).prodMk h.hasFDerivAt).fderiv
  exact DFunLike.congr_fun e v

def horField (i : ι) (a : B) := overField a (d.Γ a i).val
def verField (i : ι) (b : B) := overField (0 : B) (fun y => (d.coefficients i).theta y b)

omit [FiniteDimensional ℂ B] in
theorem hor_diff (i : ι) (ht : t ∈ U) (a : B) :
    DifferentiableAt ℝ (d.horField i a) t :=
  over_diff a ((d.Γ a i).property.1.diff ht)

theorem ver_diff (i : ι) (ht : t ∈ U) (b : B) :
    DifferentiableAt ℝ (d.verField i b) t :=
  over_diff 0 ((d.theta_regular i b).diff ht)

theorem ver_commute (h : d.Harmonic) (i : ι) (ht : t ∈ U) (a b : B) :
    lieBracket ℝ (d.verField i a) (d.verField i b) t = 0 := by
  unfold lieBracket verField
  rw [over_deriv _ ((d.theta_regular i b).diff ht),
      over_deriv _ ((d.theta_regular i a).diff ht)]
  exact Prod.ext (sub_self _) (d.commuting_fderiv h i ht a b)

omit [IsScalarTower ℝ ℂ E] in
theorem hor_ver (h : d.Harmonic) (i : ι) (ht : t ∈ U) (a b : B)
    (hv : ∀ w : F, fderiv ℝ q t (0,Complex.I • w) = Complex.I • fderiv ℝ q t (0,w)) :
    fderiv ℝ q t (lieBracket ℝ (d.horField i (Complex.I • a)) (d.verField i b) t) =
      Complex.I • fderiv ℝ q t (lieBracket ℝ (d.horField i a) (d.verField i b) t) := by
  have e := d.mixed_fderiv h i ht a b
  rw [sub_eq_sub_iff_sub_eq_sub,← smul_sub] at e
  unfold lieBracket horField verField
  rw [over_deriv _ ((d.theta_regular i b).diff ht),
    over_deriv _ ((d.Γ (Complex.I • a) i).property.1.diff ht),
    over_deriv _ ((d.theta_regular i b).diff ht),
    over_deriv _ ((d.Γ a i).property.1.diff ht)]
  simp only [Prod.mk_sub_mk,sub_self,overField,e,hv]

omit [IsScalarTower ℝ ℂ E] in
theorem vertical_ver (i : ι) (ht : t ∈ U) (w : F) (b : B)
    (hv : ∀ v : F, fderiv ℝ q t (0,Complex.I • v) = Complex.I • fderiv ℝ q t (0,v)) :
    fderiv ℝ q t (lieBracket ℝ (fun _ => (0,Complex.I • w)) (d.verField i b) t) =
      Complex.I • fderiv ℝ q t (lieBracket ℝ (fun _ => (0,w)) (d.verField i b) t) := by
  unfold lieBracket verField
  rw [over_deriv _ ((d.theta_regular i b).diff ht),over_deriv _ ((d.theta_regular i b).diff ht)]
  have e (v : F) : fderiv ℝ (fun _ : B × F => ((0 : B),v)) t = 0 :=
    (hasFDerivAt_const _ _).fderiv
  simp only [e,zero_apply,sub_zero,d.theta_cr i ht,hv]

/-- A real chart in which both the horizontal and the vertical
lifts intertwine multiplication by i. -/
structure Compatible (i : ι) (q : B × F → E) (t : B × F) : Prop where
  coord : Coordinates q t
  horizontal : ∀ a, push q (d.horField i (Complex.I • a)) =ᶠ[𝓝 t]
    fun y => Complex.I • push q (d.horField i a) y
  vertical : ∀ w : F, (fun y => fderiv ℝ q y (0,Complex.I • w)) =ᶠ[𝓝 t]
    fun y => Complex.I • fderiv ℝ q y (0,w)

variable {d} {i : ι}

theorem Compatible.hol (c : d.Compatible i q t) (h : d.Harmonic) (ht : t ∈ U) (b : B)
    {Y : E → E} (r : push q (d.verField i b) =ᶠ[𝓝 t] Y ∘ q) :
    DifferentiableAt ℂ Y (q t) := by
  apply c.coord.holomorphic (d.ver_diff i ht b) r
  rintro ⟨a,u⟩
  let w := u - (d.Γ a i).val t
  have ed : (a,u) = d.horField i a t + (0,w) :=
    Prod.ext (add_zero _).symm (by simp [horField,overField,w])
  have ev (z : F) : fderiv ℝ q t (0,Complex.I • z) =
      Complex.I • fderiv ℝ q t (0,z) := (c.vertical z).eq_of_nhds
  have ea : fderiv ℝ q t (d.horField i (Complex.I • a) t) =
      Complex.I • fderiv ℝ q t (d.horField i a t) := (c.horizontal a).eq_of_nhds
  have ra := rotate c.coord.smooth (d.hor_diff i ht a) (d.hor_diff i ht (Complex.I • a))
    (d.ver_diff i ht b) (c.horizontal a) (d.hor_ver h i ht a b ev)
  have rw' := rotate c.coord.smooth (differentiableAt_const (0,w))
    (differentiableAt_const (0,Complex.I • w)) (d.ver_diff i ht b)
    (c.vertical w) (d.vertical_ver i ht w b ev)
  refine ⟨d.horField i (Complex.I • a) t + (0,Complex.I • w),?_,?_⟩
  · rw [ed,map_add,map_add,ea,ev,smul_add]
  · rw [ed,map_add,map_add,ra,rw',smul_add]

theorem Compatible.commuting (c : d.Compatible i q t) (h : d.Harmonic) (ht : t ∈ U)
    (a b : B) {Y Z : E → E} (r : push q (d.verField i a) =ᶠ[𝓝 t] Y ∘ q)
    (s : push q (d.verField i b) =ᶠ[𝓝 t] Z ∘ q) :
    lieBracket ℂ Y Z (q t) = 0 :=
  c.coord.commute (d.ver_diff i ht a) (d.ver_diff i ht b) r s
    (c.hol h ht a r) (c.hol h ht b s) (d.ver_commute h i ht a b)

end NonlinearBKNMorphism.Graphs.Hamiltonian.CoordinatePair
