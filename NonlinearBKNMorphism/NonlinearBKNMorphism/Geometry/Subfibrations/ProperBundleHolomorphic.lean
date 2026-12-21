import NonlinearBKNMorphism.Geometry.Subfibrations.ProperBundleModel
import NonlinearBKNMorphism.Geometry.Subfibrations.ProperBundleTypical
import NonlinearBKNMorphism.Geometry.Subfibrations.ActionFlow

/-!
# Ehresmann's theorem for proper holomorphic submersions

This version takes the complex manifold derivative directly. The
typical fiber is a compact complex submanifold, with holomorphic
inclusion and injective complex differential.
-/

noncomputable section
namespace NonlinearBKNMorphism.Subfibrations.ProperBundle

open Set Coupling.Global
open scoped Manifold ContDiff

variable {B E T S : Type*}
  [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedSpace ℂ B] [IsScalarTower ℝ ℂ B]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E]
  [FiniteDimensional ℂ B] [FiniteDimensional ℂ E]
  [TopologicalSpace T] [T2Space T] [ChartedSpace E T] [IsManifold 𝓘(ℂ,E) 1 T]
  [TopologicalSpace S] [T2Space S] [ChartedSpace B S] [IsManifold 𝓘(ℂ,B) 1 S]
  {f : T → S}

local notation "W" => RankModel ℂ (Module.finrank ℂ E - Module.finrank ℂ B)
local notation "CE" => 𝓘(ℂ,E)
local notation "CB" => 𝓘(ℂ,B)
local notation "CW" => 𝓘(ℂ,W)
local notation "Y" s => {x : T // f x = s}

theorem holomorphic (hf : MDifferentiable CE CB f)
    (onto : ∀ x, Function.Surjective (mfderiv CE CB f x))
    (hp : IsProperMap f) (s : S) (hs : ∃ x, f x = s) :
    ∃ A : ChartedSpace W (Y s), letI := A
      CompactSpace (Y s) ∧ IsManifold CW 1 (Y s) ∧
      MDifferentiable CW CE (Subtype.val : (Y s) → T) ∧
      (∀ x : Y s, Function.Injective (mfderiv CW CE (Subtype.val : (Y s) → T) x)) ∧
      ∃ c : ProductChart B E W f (Y s), s ∈ c.U ∧ ∀ y : Y s, c.e y.val = (s,y) := by
  have h := smooth_of_complex (holomorphic_smooth hf)
  have d (x : T) (v : E) : D E B f x v = mfderiv CE CB f x v :=
    real_mfderiv_complex (hf x) ((h x).mdifferentiableAt (by simp)) v
  have cr (x : T) (v : E) : D E B f x (Complex.I • v) = Complex.I • D E B f x v := by
    rw [d,d]
    exact map_smul (mfderiv CE CB f x) Complex.I v
  have sur (x : T) : Function.Surjective (D E B f x) := by
    intro b
    obtain ⟨v,hv⟩ := onto x b
    exact ⟨v,(d x v).trans hv⟩
  obtain ⟨A,hc,hm,hr,hi,hj,U,e,ho,hu,hd,ht,hq,he,ha,hb⟩ :=
    proper_model h cr sur hp s hs
  let _ := A
  refine ⟨A,hc,hm,hi,?_,⟨U,e,ho,hd,ht,hq,ha,hb⟩,hu,he⟩
  intro x v w hv
  have l := real_mfderiv_complex (hi x) ((hr x).mdifferentiableAt (by simp))
  exact hj x ((l v).trans (hv.trans (l w).symm))

theorem holomorphic_fixed [PreconnectedSpace S] (hf : MDifferentiable CE CB f)
    (onto : ∀ x, Function.Surjective (mfderiv CE CB f x))
    (hp : IsProperMap f) (hs : Function.Surjective f) (s₀ : S) :
    ∃ A : ChartedSpace W (Y s₀), letI := A
      CompactSpace (Y s₀) ∧ IsManifold CW 1 (Y s₀) ∧
      MDifferentiable CW CE (Subtype.val : (Y s₀) → T) ∧
      (∀ x : Y s₀, Function.Injective (mfderiv CW CE (Subtype.val : (Y s₀) → T) x)) ∧
      ∀ s : S, ∃ c : ProductChart B E W f (Y s₀), s ∈ c.U := by
  classical
  choose A h using fun s => holomorphic hf onto hp s (hs s)
  let _ : ∀ t : S, ChartedSpace W (Y t) := A
  choose c hm _he using fun s => (h s).2.2.2.2
  refine ⟨A s₀,(h s₀).1,(h s₀).2.1,(h s₀).2.2.1,(h s₀).2.2.2.1,?_⟩
  intro s
  obtain ⟨d⟩ := ProductChart.same_fiber (F := fun t => Y t) c hm s₀ s
  exact ⟨(c s).replaceFiber d,hm s⟩

end NonlinearBKNMorphism.Subfibrations.ProperBundle

