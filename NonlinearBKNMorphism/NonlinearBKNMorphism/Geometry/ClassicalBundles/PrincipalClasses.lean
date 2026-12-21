import NonlinearBKNMorphism.Geometry.ClassicalBundles.PrincipalAdjoint

/-!
# The adjoint bundle and the quotient of the vertical tangent bundle

A class in the fiber of the adjoint bundle is recorded by its Lie algebra
representative at each point of the principal fiber. Equality of such
classes is exactly the orbit relation, both for pairs and for tangents.
-/

noncomputable section

open Filter Set
open scoped Topology Manifold ContDiff
open NonlinearHodge.PaperGeometry NonlinearHodge.PaperGeometry.AssociatedHiggs
open NzLean.DifferentialGeometry.Lemma232 NzLean.ComplexGeometry.AssociatedBundle


namespace NonlinearBKNMorphism.ClassicalBundles.Principal

universe u

variable {G S : ComplexManifold.{u}} [Group G.carrier]
  {P E : Type u} [NormedSpace ℝ S.model] [IsScalarTower ℝ ℂ S.model]
  [NormedSpace ℝ G.model] [IsScalarTower ℝ ℂ G.model]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace P] [ChartedSpace E P]
  (D : NzLean.ComplexGeometry.AssociatedBundle.Principal S G P E)

open NonlinearBKNMorphism.Subfibrations
open NonlinearBKNMorphism.Subfibrations.Associated

local notation "B" => 𝓘(ℝ,S.model)
local notation "J" => 𝓘(ℝ,E)
local notation "K" => 𝓘(ℝ,G.model)
local notation "L" => ModelWithCorners.prod B K
local notation "C" => 𝓘(ℂ,G.model)

open ComplexFiberBundle.Geometry.HarmonicMetrics
open NonlinearBKNMorphism.Dolbeault

abbrev FiberPoint (s : S.carrier) := {p : P // D.proj p = s}

variable {s : S.carrier}

def move (p : FiberPoint D s) (g : G.carrier) : FiberPoint D s :=
  ⟨D.right p.val g,(D.over _ _).trans p.property⟩

theorem move_one (p : FiberPoint D s) : move D p 1 = p :=
  Subtype.ext (D.right_one _)

theorem move_mul (p : FiberPoint D s) (g h : G.carrier) :
    move D (move D p g) h = move D p (g * h) :=
  Subtype.ext (D.right_mul _ _ _)

def based (s : S.carrier) (i : Frame D s) : FiberPoint D s := ⟨i.sec s,i.over _ i.mem⟩

theorem based_move (i : Frame D s) (p : FiberPoint D s) :
    move D (based D s i) (i.coord p.val) = p := by
  apply Subtype.ext
  change D.right (i.sec s) (i.coord p.val) = p.val
  have h := i.recover p.val (p.property.symm ▸ i.mem)
  rwa [p.property] at h

theorem move_injective (p : FiberPoint D s) : Function.Injective (move D p) := by
  obtain ⟨i⟩ := D.charts s
  intro g h e
  have eq := congrArg (fun q : FiberPoint D s => i.coord q.val) e
  rw [← based_move D i p,move_mul,move_mul] at eq
  change i.coord (D.right (i.sec s) _) = i.coord (D.right (i.sec s) _) at eq
  rw [i.coord_sec s i.mem,i.coord_sec s i.mem] at eq
  exact mul_left_cancel eq

theorem move_surjective (p : FiberPoint D s) : Function.Surjective (move D p) := by
  obtain ⟨i⟩ := D.charts s
  intro q
  refine ⟨(i.coord p.val)⁻¹ * i.coord q.val,?_⟩
  exact (congrArg (fun r => move D r ((i.coord p.val)⁻¹ * i.coord q.val))
    (based_move D i p).symm).trans (by rw [move_mul,mul_inv_cancel_left,based_move])

def ratio (p q : FiberPoint D s) : G.carrier := (move_surjective D p q).choose

theorem move_ratio (p q : FiberPoint D s) : move D p (ratio D p q) = q :=
  (move_surjective D p q).choose_spec

theorem ratio_self (p : FiberPoint D s) : ratio D p p = 1 :=
  move_injective D p ((move_ratio D p p).trans (move_one D p).symm)

theorem ratio_move (p q : FiberPoint D s) (g : G.carrier) :
    ratio D p (move D q g) = ratio D p q * g := by
  apply move_injective D p
  rw [move_ratio,← move_mul,move_ratio]

def adFiber (s : S.carrier) : Submodule ℂ (FiberPoint D s → G.model) where
  carrier := {f | ∀ p g, f (move D p g) = localAd G g⁻¹ (f p)}
  zero_mem' := fun _ _ => (map_zero _).symm
  add_mem' := by
    intro f h hf hh p g
    rw [Pi.add_apply,Pi.add_apply,hf p g,hh p g,map_add]
  smul_mem' := by
    intro z f hf p g
    rw [Pi.smul_apply,Pi.smul_apply,hf p g,map_smul]

def adClass (p : FiberPoint D s) (a : G.model) : adFiber D s :=
  ⟨fun q => localAd G (ratio D p q)⁻¹ a,by
    let _ := principalLieGroup D
    intro q g
    dsimp only
    rw [ratio_move,mul_inv_rev,localAd_mul,ContinuousLinearMap.comp_apply]⟩

theorem adClass_at (p : FiberPoint D s) (a : G.model) : (adClass D p a).val p = a := by
  change localAd G (ratio D p p)⁻¹ a = a
  rw [ratio_self,inv_one,localAd_eq_adjointD,adjointD_one]
  rfl

def adEval (p : FiberPoint D s) : adFiber D s ≃ₗ[ℂ] G.model where
  toFun x := x.val p
  invFun := adClass D p
  left_inv := by
    intro f
    apply Subtype.ext
    funext q
    exact (f.property p (ratio D p q)).symm.trans (congrArg f.val (move_ratio D p q))
  right_inv := adClass_at D p
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem adClass_move (p : FiberPoint D s) (a : G.model) (g : G.carrier) :
    adClass D (move D p g) (localAd G g⁻¹ a) = adClass D p a := by
  apply (adEval D (move D p g)).injective
  change (adClass D (move D p g) _).val _ = (adClass D p a).val (move D p g)
  rw [adClass_at,(adClass D p a).property,adClass_at]

theorem adClass_eq_iff (p q : FiberPoint D s) (a b : G.model) :
    adClass D p a = adClass D q b ↔
      ∃ g : G.carrier, move D p g = q ∧ localAd G g⁻¹ a = b := by
  constructor
  · intro h
    exact ⟨ratio D p q,move_ratio D p q,
      (congrArg (fun x : adFiber D s => x.val q) h).trans (adClass_at D q b)⟩
  · rintro ⟨g,rfl,rfl⟩
    exact (adClass_move D p a g).symm

def qP (p : FiberPoint D s) : verticalSpace D p.val ≃ₗ[ℂ] adFiber D s :=
  (fundamentalEquiv D p.val).symm.trans (adEval D p).symm

theorem qP_fundamental (p : FiberPoint D s) (a : G.model) :
    qP D p (fundamentalEquiv D p.val a) = adClass D p a := by
  change adClass D p ((fundamentalEquiv D p.val).symm (fundamentalEquiv D p.val a)) = _
  rw [LinearEquiv.symm_apply_apply]

theorem qP_eq_iff (p q : FiberPoint D s) (v : verticalSpace D p.val)
    (w : verticalSpace D q.val) :
    qP D p v = qP D q w ↔
      ∃ g : G.carrier, move D p g = q ∧
        mfderiv J J (fun z => D.right z g) p.val v.val = w.val := by
  obtain ⟨a,rfl⟩ := (fundamentalEquiv D p.val).surjective v
  obtain ⟨b,rfl⟩ := (fundamentalEquiv D q.val).surjective w
  rw [qP_fundamental,qP_fundamental,adClass_eq_iff]
  constructor
  · rintro ⟨g,rfl,rfl⟩
    exact ⟨g,rfl,right_fundamental D p.val g a⟩
  · rintro ⟨g,rfl,h⟩
    refine ⟨g,rfl,(fundamentalEquiv D (D.right p.val g)).injective (Subtype.ext ?_)⟩
    exact (right_fundamental D p.val g a).symm.trans h

end NonlinearBKNMorphism.ClassicalBundles.Principal
