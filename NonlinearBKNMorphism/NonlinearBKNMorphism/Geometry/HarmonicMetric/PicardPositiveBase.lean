import NonlinearBKNMorphism.Geometry.HarmonicMetric.PicardLevi

/-!
# A positive line on the parameter curve

The central ruling is untwisted. Any immersed curve there acquires a
positive line by restriction of a vertically positive metric, using the
ordinary pullback of the line atlas and its Chern form.
-/

noncomputable section
namespace NonlinearBKNMorphism.Polarized.Jumping.Ruled.Branch
open Set Filter Topology Manifold
open scoped Manifold ContDiff Classical
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open Coupling.Global Subfibrations Bochner Bochner.Line.Atlas
local notation "J" => 𝓘(ℂ,ℂ)
local notation "M" => ((ℂ × ℂ) × ℂ)
local notation "K" => 𝓘(ℂ,M)
local notation "Z" => Coord 2
local notation "J₂" => 𝓘(ℂ,Coord 2)
local notation "R" => 𝓘(ℝ,M)
local notation "R₂" => 𝓘(ℝ,Coord 2)
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 240000

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [T2Space S]
    [IsManifold 𝓘(ℂ,ℂ) ∞ S] (B : Branch S)

def RelPositive (L : Line.Atlas M B.atlas.Projective) : Prop :=
  ∀ x, ∀ v : M, D M ℂ B.atlas.base x v = 0 → v ≠ 0 →
    0 < val L.c₁ x ![v,Complex.I • v]

omit [T2Space S] [IsManifold J ∞ S] in
theorem center_twist : B.twist B.o = 1 := by
  rw [twist,index,ite_eq_left (B.mem _),multiplier,B.special]
  simp

theorem insert_injective (s : S) (y : Twisted (B.twist s)) :
    Function.Injective (D Z M (B.insert s) y) := by
  let _ := realAtlasOfComplex (Coord 2) (Twisted (B.twist s))
  obtain ⟨g,hg,he⟩ := B.fiber_leftInverse (B.index s) s (B.in_chart s) (B.twist s) rfl y
  have hd := he.mfderiv_eq (I := R₂) (I' := R₂)
  rw [mfderiv_comp y ((smoothAt_of_complex hg).mdifferentiableAt (by simp))
    ((smoothAt_of_complex (B.fiber_hol (B.index s) s (B.in_chart s) (B.twist s) rfl y)).mdifferentiableAt (by simp)),mfderiv_id] at hd
  intro v w hv
  exact ((DFunLike.congr_fun hd v).symm.trans
    (congrArg (mfderiv R R₂ g (B.insert s y)) hv)).trans (DFunLike.congr_fun hd w)

theorem base_line (L : Line.Atlas M B.atlas.Projective) (hp : B.RelPositive L)
    (h : ∃ f : S → Twisted 1, ContMDiff J J₂ ∞ f ∧
      ∀ x, Function.Injective (D ℂ Z f x)) :
    ∃ A : Line.Atlas ℂ S, Subfibrations.Hermitian (complexJ ℂ S) A.c₁ := by
  rw [← B.center_twist] at h
  obtain ⟨f,hf,hi⟩ := h
  let F := B.insert B.o ∘ f
  have hj : ContMDiff J₂ K ∞ (B.insert B.o) := B.fiber_hol _ _ _ _ rfl
  have hF : ContMDiff J K ∞ F := hj.comp hf
  have hd := hF.mdifferentiable (by simp)
  have hr : ContMDiff 𝓘(ℝ,ℂ) R ∞ F := fun x => smoothAt_of_complex (hF x)
  have he : B.atlas.base ∘ F = fun _ => B.o :=
    funext fun x => congrArg Prod.fst (B.proj_fiber _ _ _ _ (f x))
  have hv (x : S) (v : ℂ) : D M ℂ B.atlas.base (F x) (D ℂ M F x v) = 0 := by
    have h := mfderiv_comp x ((smoothAt_of_complex (B.atlas.base_hol (F x))).mdifferentiableAt
      (by simp)) ((hr x).mdifferentiableAt (by simp))
    rw [he,mfderiv_const] at h
    exact DFunLike.congr_fun h.symm v
  have hinj (x : S) : Function.Injective (D ℂ M F x) := by
    have h := mfderiv_comp x ((smoothAt_of_complex (hj (f x))).mdifferentiableAt (by simp))
      ((smoothAt_of_complex (hf x)).mdifferentiableAt (by simp))
    intro v w hvw
    exact hi x (B.insert_injective _ _
      (((DFunLike.congr_fun h v).symm.trans hvw).trans (DFunLike.congr_fun h w)))
  let N := pullback F hd L
  refine ⟨N,N.smooth_c₁,N.type_c₁,?_⟩
  rintro ⟨x,v⟩ hn
  have hn' : D ℂ M F x v ≠ 0 :=
    fun hh => hn (hinj x (hh.trans (map_zero _).symm))
  have hfI : D ℂ M F x (Complex.I • (show ℂ from v)) =
      Complex.I • (D ℂ M F x v) :=
    pseudoHolomorphic_of_smooth hF hr x v
  change 0 < val (pullback F hd L).c₁ x ![show ℂ from v,Complex.I • (show ℂ from v)]
  rw [c₁_pullback,val_pull,hfI]
  exact hp _ _ (hv _ _) hn'

end NonlinearBKNMorphism.Polarized.Jumping.Ruled.Branch
