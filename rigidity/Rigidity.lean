import Mathlib

/-!
# Constant lists are the only minimizers

For three-letter lists that do not depend on the letters chosen so far, the
number of compatible square-free words equals the ternary count only if every
list is the same set. The proof uses the two rooted comparisons `H1` and `H2`
of the reduction `R2` of the Left to Solve problem
`square-free-words-from-three-letter-lists`.

The first part repeats the catalogue definitions and the lemmas of that
reduction. The new material starts at `good`. The namespace `Thue` proves that
ternary square-free words of every length exist, by taking differences of the
Thue–Morse sequence.
-/

/-! ## Thue's theorem -/

namespace Thue

def tm (n : Nat) : Nat :=
  if n = 0 then 0
  else if n % 2 = 0 then tm (n / 2)
  else 1 - tm (n / 2)
termination_by n

theorem tm_le_one (n : Nat) : tm n ≤ 1 := by
  unfold tm
  split
  · omega
  · split
    · have := tm_le_one (n / 2)
      omega
    · omega
termination_by n

theorem tm_two_mul (k : Nat) : tm (2 * k) = tm k := by
  by_cases hk : k = 0
  · subst hk; rfl
  · conv => lhs; unfold tm
    have h1 : ¬ (2 * k = 0) := by omega
    have h2 : (2 * k) % 2 = 0 := by omega
    have h3 : (2 * k) / 2 = k := by omega
    simp [h1, h2, h3]

theorem tm_two_mul_add_one (k : Nat) : tm (2 * k + 1) = 1 - tm k := by
  conv => lhs; unfold tm
  have h3 : (2 * k + 1) / 2 = k := by omega
  simp [h3]

theorem tm_even_pair (k : Nat) : tm (2 * k) + tm (2 * k + 1) = 1 := by
  rw [tm_two_mul, tm_two_mul_add_one]
  have := tm_le_one k
  omega

def TmOverlap (L i : Nat) : Prop :=
  ∀ m, m ≤ L → tm (i + m) = tm (i + L + m)

theorem tm_no_overlap (L : Nat) (hL : 0 < L) : ∀ i, ¬ TmOverlap L i := by
  by_cases hodd : L % 2 = 1
  · intro i hov
    have hstep : ∀ m, m < L → tm (i + m) + tm (i + m + 1) = 1 := by
      intro m hm
      by_cases he : (i + m) % 2 = 0
      · let k := (i + m) / 2
        have hk0 : i + m = 2 * k := by omega
        rw [hk0]
        exact tm_even_pair k
      · let k := (i + L + m) / 2
        have hk0 : i + L + m = 2 * k := by omega
        have hk1 : i + L + (m + 1) = 2 * k + 1 := by omega
        have e0 := hov m (by omega)
        have e1 := hov (m + 1) (by omega)
        have heq1 : i + m + 1 = i + (m + 1) := by omega
        rw [e0, heq1, e1, hk0, hk1]
        exact tm_even_pair k
    have halt : ∀ m, m ≤ L →
        (m % 2 = 0 → tm (i + m) = tm i) ∧ (m % 2 = 1 → tm (i + m) + tm i = 1) := by
      intro m
      induction m with
      | zero =>
        intro _
        simp
      | succ m ih =>
        intro hm
        have ⟨ih0, ih1⟩ := ih (by omega)
        have hs := hstep m (by omega)
        have heq : i + (m + 1) = i + m + 1 := by omega
        rw [heq]
        omega
    have hL1 := (halt L (Nat.le_refl L)).2 hodd
    have h0 := hov 0 (by omega)
    simp only [Nat.add_zero] at h0
    omega
  · intro i hov
    let M := L / 2
    have hLM : L = 2 * M := by omega
    have hMpos : 0 < M := by omega
    have hMlt : M < L := by omega
    let j := i / 2
    have hsub : TmOverlap M j := by
      by_cases hi : i % 2 = 0
      · have hij : i = 2 * j := by omega
        intro s hs
        have e := hov (2 * s) (by omega)
        have a1 : i + 2 * s = 2 * (j + s) := by omega
        have a2 : i + L + 2 * s = 2 * (j + M + s) := by omega
        rw [a1, a2, tm_two_mul, tm_two_mul] at e
        exact e
      · have hij : i = 2 * j + 1 := by omega
        intro s hs
        by_cases hsM : s < M
        · have e := hov (2 * s) (by omega)
          have a1 : i + 2 * s = 2 * (j + s) + 1 := by omega
          have a2 : i + L + 2 * s = 2 * (j + M + s) + 1 := by omega
          rw [a1, a2, tm_two_mul_add_one, tm_two_mul_add_one] at e
          have b1 := tm_le_one (j + s)
          have b2 := tm_le_one (j + M + s)
          omega
        · have hs_eq : s = M := by omega
          rw [hs_eq]
          have e := hov (2 * M - 1) (by omega)
          have a1 : i + (2 * M - 1) = 2 * (j + M) := by omega
          have a2 : i + L + (2 * M - 1) = 2 * (j + M + M) := by omega
          rw [a1, a2, tm_two_mul, tm_two_mul] at e
          exact e
    exact tm_no_overlap M hMpos j hsub
termination_by L

def thueWord (n : Nat) : Fin 3 :=
  ⟨tm (n + 1) + 1 - tm n, by
    have := tm_le_one n
    have := tm_le_one (n + 1)
    omega⟩

theorem thueWord_squareFree (start len : Nat) (hlen : 0 < len) :
    ∃ j : Fin len, thueWord (start + j.val) ≠ thueWord (start + len + j.val) := by
  apply Classical.byContradiction
  intro hno
  have hall : ∀ k, k < len → (thueWord (start + k)).val = (thueWord (start + len + k)).val := by
    intro k hk
    apply Classical.byContradiction
    intro hne
    apply hno
    refine ⟨⟨k, hk⟩, ?_⟩
    intro heq
    exact hne (congrArg Fin.val heq)
  have htele : ∀ m, m ≤ len →
      tm (start + m) + tm (start + len) = tm (start + len + m) + tm start := by
    intro m
    induction m with
    | zero =>
      intro _
      simp [Nat.add_comm]
    | succ m ih =>
      intro hm
      have ihm := ih (by omega)
      have eqm := hall m (by omega)
      simp only [thueWord] at eqm
      have b1 := tm_le_one (start + m)
      have b2 := tm_le_one (start + m + 1)
      have b3 := tm_le_one (start + len + m)
      have b4 := tm_le_one (start + len + m + 1)
      have a1 : start + (m + 1) = start + m + 1 := by omega
      have a2 : start + len + (m + 1) = start + len + m + 1 := by omega
      rw [a1, a2]
      omega
  have htop := htele len (Nat.le_refl len)
  have b0 := tm_le_one start
  have b1 := tm_le_one (start + len)
  have b2 := tm_le_one (start + len + len)
  have hsame : tm (start + len) = tm start := by omega
  have hov : TmOverlap len start := by
    intro m hm
    have hm_eq := htele m hm
    omega
  exact tm_no_overlap len hlen start hov

end Thue

namespace OMA.S_square_free_words_from_three_letter_lists

def SquareFree {α : Type} {n : ℕ} (w : Fin n → α) : Prop :=
  ∀ (start len : ℕ), 0 < len → (h : start + 2 * len ≤ n) →
    ∃ j : Fin len,
      w ⟨start + j.val, by omega⟩ ≠ w ⟨start + len + j.val, by omega⟩

noncomputable def listCount {α : Type} {n : ℕ} (L : Fin n → Finset α) : ℕ := by
  classical
  exact (Finset.univ.filter
    (fun w : (i : Fin n) → ↥(L i) => SquareFree (fun i => (w i).val))).card

noncomputable def ternaryCount (n : ℕ) : ℕ := by
  classical
  exact (Finset.univ.filter (fun w : Fin n → Fin 3 => SquareFree w)).card

end OMA.S_square_free_words_from_three_letter_lists

namespace OMA.R_square_free_words_from_three_letter_lists_R2
open OMA.S_square_free_words_from_three_letter_lists Finset
open scoped Classical

/-- The two possible initial triples on a fixed alphabet. -/
def H1 : Prop :=
  ∀ k : ℕ,
    let good := fun w : List (Fin 3) => ∀ x u y : List (Fin 3), u ≠ [] → w ≠ x ++ u ++ u ++ y
    let F := fun t : List (Fin 3) =>
      (Finset.univ.filter (fun f : Fin k → Fin 3 => good (t ++ List.ofFn f))).card
    F [0,1,0] ≤ F [0,1,2]

/-- Rooted comparison at the first fourth letter. A fixed history t
uses exactly the three letters named by e. After the new letter d, count
continuations on arbitrary lists. This count dominates the number of
ternary continuations after any single old digit c. -/
def H2 : Prop :=
  ∀ (α : Type) (t : List α) (e : α → Fin 3) (d : α),
    (∀ a ∈ t, ∀ b ∈ t, e a = e b → a = b) →
    (∀ i : Fin 3, i ∈ t.map e) → d ∉ t →
    ∀ (c : Fin 3) (k : ℕ) (L : Fin k → Finset α), (∀ i, (L i).card = 3) →
      let good := fun {β : Type} (w : List β) => ∀ x u y : List β, u ≠ [] → w ≠ x ++ u ++ u ++ y
      (Finset.univ.filter (fun f : Fin k → Fin 3 =>
        good (t.map e ++ [c] ++ List.ofFn f))).card ≤
      (Finset.univ.filter (fun f : (i : Fin k) → ↥(L i) =>
        good (t ++ [d] ++ List.ofFn (fun i => (f i).val)))).card

variable {α : Type} {n : ℕ}

/-- Partition continuations by their first letter, including the empty tail. -/
theorem sumBranches (L : Fin (n+1) → Finset α) (P : List α → Prop) :
    (univ.filter (fun f : (i : Fin (n+1)) → ↥(L i) =>
      P (List.ofFn (fun i => (f i).val)))).card =
      ∑ a ∈ L 0, (univ.filter (fun f : (i : Fin n) → ↥(L i.succ) =>
        P (a :: List.ofFn (fun i => (f i).val)))).card := by
  let tail (a : α) := univ.filter fun f : (i : Fin n) → ↥(L i.succ) =>
    P (a :: List.ofFn (fun i => (f i).val))
  let T (a : ↥(L 0)) := (tail a.val).image
    (fun g => Fin.cons (α := fun i => ↥(L i)) a g)
  have e : (univ.filter (fun f : (i : Fin (n+1)) → ↥(L i) =>
      P (List.ofFn (fun i => (f i).val)))) = (L 0).attach.biUnion T := by
    ext f
    simp only [mem_filter, mem_univ, true_and, mem_biUnion, mem_attach, T, mem_image, tail]
    constructor
    · intro h
      refine ⟨f 0, fun i => f i.succ, ?_, ?_⟩
      · rwa [List.ofFn_succ] at h
      · funext i
        cases i using Fin.cases <;> simp
    · rintro ⟨a,g,h,rfl⟩
      simpa [List.ofFn_succ] using h
  rw [e, card_biUnion]
  · refine Eq.trans ?_ (sum_attach (L 0) (fun a => (tail a).card))
    refine sum_congr rfl (fun a _ => card_image_of_injective _ ?_)
    intro g h he
    funext i
    simpa using congrFun he i.succ
  · intro a _ b _ h
    apply disjoint_left.mpr
    intro f hf hg
    obtain ⟨x,_,rfl⟩ := mem_image.mp hf
    obtain ⟨y,_,he⟩ := mem_image.mp hg
    exact h (by simpa using (congrFun he 0).symm)

/-- Replacing a partial injection on the available set by a bound on its
complement avoids choosing a bijection separately for each vertex. -/
theorem cover {B C : Finset α} {e : α → Fin 3} (hB : B.card = 3) (hC : C ⊆ B)
    (he : Set.InjOn e (C : Set α)) (R : Fin 3 → ℕ) (V : α → ℕ)
    (hit : ∀ a ∈ C, R (e a) ≤ V a)
    (miss : ∀ a ∈ B, a ∉ C → ∀ x, R x ≤ V a) :
    ∑ x, R x ≤ ∑ a ∈ B, V a := by
  have hi : C.image e ⊆ univ := subset_univ _
  have hc : (univ \ C.image e).card = (B \ C).card := by
    rw [card_sdiff_of_subset hi,card_sdiff_of_subset hC,card_image_of_injOn he,hB]
    simp
  rw [← sum_sdiff hi,← sum_sdiff hC,sum_image he]
  refine add_le_add ?_ (sum_le_sum hit)
  obtain ⟨m,_,hm⟩ := exists_max_image univ R univ_nonempty
  calc
    _ ≤ ∑ _x ∈ univ \ C.image e, R m := sum_le_sum (fun x _ => hm x (mem_univ _))
    _ = ∑ _a ∈ B \ C, R m := by rw [sum_const,sum_const,hc]
    _ ≤ _ := sum_le_sum (fun a ha => miss a (mem_sdiff.mp ha).1 (mem_sdiff.mp ha).2 m)

theorem good_ofFn_iff (w : Fin n → α) :
    (∀ x u y : List α, u ≠ [] → List.ofFn w ≠ x ++ u ++ u ++ y) ↔ SquareFree w := by
  constructor
  · intro hg a m hm ha
    by_contra! he
    let r := (List.ofFn w).drop a
    have hr : r.length = n - a := by simp [r]
    have hu : (r.take m).length = m := by rw [List.length_take]; omega
    have hv : ((r.drop m).take m).length = m := by
      rw [List.length_take,List.length_drop]; omega
    have eq : r.take m = (r.drop m).take m := by
      apply List.ext_getElem (hu.trans hv.symm)
      intro j hj hj'
      simp only [r,List.drop_drop,List.getElem_take,List.getElem_drop,List.getElem_ofFn]
      exact he ⟨j,by omega⟩
    apply hg ((List.ofFn w).take a) (r.take m) ((r.drop m).drop m)
    · intro e
      simp [e] at hu
      omega
    rw [List.append_assoc,List.append_assoc]
    have htail : r.take m ++ (r.drop m).drop m = r.drop m := by
      rw [eq,List.take_append_drop]
    rw [htail,List.take_append_drop]
    exact (List.take_append_drop a (List.ofFn w)).symm
  intro hs x u y hu e
  have hlen := congrArg List.length e
  simp only [List.length_ofFn,List.length_append] at hlen
  obtain ⟨j,hj⟩ := hs x.length u.length (List.length_pos_of_ne_nil hu) (by omega)
  rw [List.append_assoc,List.append_assoc] at e
  have read (v : List α) (ev : List.ofFn w = v) (i : ℕ) (hi : i < n) :
      w ⟨i,hi⟩ = v[i]'(by rw [← ev,List.length_ofFn]; exact hi) := by
    subst v
    simp
  apply hj
  rw [read _ e (x.length + j.val) (by omega),
    read _ e (x.length + u.length + j.val) (by omega)]
  rw [List.getElem_append_right (by omega), List.getElem_append_left (by omega),
    List.getElem_append_right (by omega), List.getElem_append_right (by omega),
    List.getElem_append_left (by omega)]
  congr 1
  omega

theorem short_binary {t : List (Fin 3)} {c : Fin 3}
    (hg : ∀ x u y : List (Fin 3), u ≠ [] → t ≠ x ++ u ++ u ++ y)
    (hc : c ∉ t) : t.length ≤ 3 := by
  match t with
  | [] | [_] | [_,_] | [_,_,_] => simp
  | x :: y :: z :: v :: r =>
    have xy : x ≠ y := by
      rintro rfl
      exact hg [] [x] (z :: v :: r) (by simp) rfl
    have yz : y ≠ z := by
      rintro rfl
      exact hg [x] [y] (v :: r) (by simp) rfl
    have zv : z ≠ v := by
      rintro rfl
      exact hg [x,y] [z] r (by simp) rfl
    have three : ∀ a b d e : Fin 3, a ≠ b → b ≠ d → e ≠ a → e ≠ b → e ≠ d → a = d := by decide
    simp only [List.mem_cons,not_or] at hc
    have xz := three x y z c xy yz hc.1 hc.2.1 hc.2.2.1
    have yv := three y z v c yz zv hc.2.1 hc.2.2.1 hc.2.2.2.1
    subst z v
    exact (hg [] [x,y] r (by simp) rfl).elim

theorem new_digit (F : List (Fin 3) → ℕ)
    (bad : ∀ t, ¬ (∀ x u y : List (Fin 3), u ≠ [] → t ≠ x ++ u ++ u ++ y) → F t = 0)
    (rename : ∀ (π : Equiv.Perm (Fin 3)) t, F (t.map π) = F t)
    (h₀ : F [0,1,0] ≤ F [0,1,2])
    {t : List (Fin 3)} {c : Fin 3} (hc : c ∉ t) (x : Fin 3) :
    F (t ++ [x]) ≤ F (t ++ [c]) := by
  have compare_pair {x y c : Fin 3} (hxy : x ≠ y) (hcx : c ≠ x) (hcy : c ≠ y) :
      F [x,y,x] ≤ F [x,y,c] := by
    let σ : Equiv.Perm (Fin 3) := Equiv.swap 0 x
    let π : Equiv.Perm (Fin 3) := σ.trans (Equiv.swap (σ 1) y)
    have hs : σ 0 = x := Equiv.swap_apply_left _ _
    have h₁ : π 1 = y := Equiv.swap_apply_left _ _
    have h₀' : π 0 = x :=
      (Equiv.swap_apply_of_ne_of_ne (σ.injective.ne (by decide : (0 : Fin 3) ≠ 1))
        (hs.trans_ne hxy)).trans hs
    have three : ∀ x y c z : Fin 3, x ≠ y → c ≠ x → c ≠ y → z ≠ x → z ≠ y → z = c := by decide
    have h₂ := three x y c (π 2) hxy hcx hcy
      (by rw [← h₀']; exact π.injective.ne (by decide))
      (by rw [← h₁]; exact π.injective.ne (by decide))
    rw [← rename π [0,1,0],← rename π [0,1,2]] at h₀
    simpa [h₀',h₁,h₂] using h₀
  by_cases hx : x ∈ t
  · by_cases hg : ∀ r u y : List (Fin 3), u ≠ [] → t ++ [x] ≠ r ++ u ++ u ++ y
    · have hn : c ≠ x := by rintro rfl; exact hc hx
      have hl := short_binary hg (c := c) (by simp [hc,hn])
      simp only [List.length_append,List.length_cons,List.length_nil] at hl
      match t with
      | [] => simp at hx
      | [a] =>
        simp at hx
        subst x
        exact (hg [] [a] [] (by simp) rfl).elim
      | [a,b] =>
        have hab : a ≠ b := by
          rintro rfl
          exact hg [] [a] [x] (by simp) rfl
        simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at hx hc
        rcases hx with rfl|rfl
        · exact compare_pair hab hc.1 hc.2
        exact (hg [a] [x] [] (by simp) rfl).elim
      | _ :: _ :: _ :: _ => simp only [List.length_cons] at hl; omega
    rw [bad _ hg]
    exact Nat.zero_le _
  have hfix : t.map (Equiv.swap x c) = t := by
    have e : t.map (Equiv.swap x c) = t.map id := by
      apply List.map_inj_left.mpr
      intro y hy
      exact Equiv.swap_apply_of_ne_of_ne (fun e => hx (e ▸ hy)) (fun e => hc (e ▸ hy))
    simpa using e
  rw [← rename (Equiv.swap x c) (t ++ [x])]
  simp [hfix]

/-- A family of square-free continuations is invariant under relabelling. -/
theorem renameCount (π : Equiv.Perm (Fin 3)) (t : List (Fin 3)) (k : ℕ) :
    let good := fun w : List (Fin 3) => ∀ x u y : List (Fin 3), u ≠ [] → w ≠ x ++ u ++ u ++ y
    let F := fun s : List (Fin 3) =>
      (univ.filter (fun f : Fin k → Fin 3 => good (s ++ List.ofFn f))).card
    F (t.map π) = F t := by
  intro good F
  have back {w : List (Fin 3)} (p : Equiv.Perm (Fin 3)) (h : good (w.map p)) : good w := by
    intro x u y hu e
    apply h (x.map p) (u.map p) (y.map p) (by simpa)
    rw [e]
    simp
  unfold F
  apply card_bij (fun f _ i => π.symm (f i))
  · intro f hf
    refine mem_filter.mpr ⟨mem_univ _, back π ?_⟩
    simpa [List.map_ofFn, Function.comp_def] using (mem_filter.mp hf).2
  · intro f _ g _ e
    exact funext fun i => π.symm.injective (congrFun e i)
  · intro f hf
    refine ⟨fun i => π (f i), mem_filter.mpr ⟨mem_univ _,back π.symm ?_⟩, ?_⟩
    · simpa [List.map_ofFn,Function.comp_def] using (mem_filter.mp hf).2
    · ext; simp


end OMA.R_square_free_words_from_three_letter_lists_R2

namespace SquareFreeRigidity
open OMA.R_square_free_words_from_three_letter_lists_R2
open OMA.S_square_free_words_from_three_letter_lists Finset
open scoped Classical

/-- No nonempty block is immediately repeated. -/
def good {β : Type} (w : List β) : Prop := ∀ x u y : List β, u ≠ [] → w ≠ x ++ u ++ u ++ y

/-- Ternary square-free continuations of a history. -/
noncomputable def F (t : List (Fin 3)) (k : ℕ) : ℕ :=
  (univ.filter (fun f : Fin k → Fin 3 => good (t ++ List.ofFn f))).card

/-- Square-free continuations of a history that respect the lists. -/
noncomputable def C {β : Type} (t : List β) {k : ℕ} (R : Fin k → Finset β) : ℕ :=
  (univ.filter (fun f : (i : Fin k) → ↥(R i) =>
    good (t ++ List.ofFn (fun i => (f i).val)))).card

theorem bad (k : ℕ) (t : List (Fin 3)) (h : ¬ good t) : F t k = 0 := by
  unfold F
  rw [card_eq_zero, filter_eq_empty_iff]
  intro f _ hf
  apply h
  intro x u y hu e
  exact hf x u (y ++ List.ofFn f) hu (by rw [e,List.append_assoc])

theorem uniform (t : List (Fin 3)) (k : ℕ) :
    C t (fun _ : Fin k => univ) = F t k := by
  unfold F C
  apply card_bij (fun f _ i => (f i).val)
  · intro f hf
    exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hf).2⟩
  · intro f _ g _ e
    exact funext fun i => Subtype.ext (congrFun e i)
  · intro f hf
    exact ⟨fun i => ⟨f i,mem_univ _⟩,mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hf).2⟩,rfl⟩

theorem step {β : Type} (t : List β) {k : ℕ} (R : Fin (k+1) → Finset β) :
    C t R = ∑ a ∈ R 0, C (t ++ [a]) (fun i : Fin k => R i.succ) := by
  simpa only [C,good,List.append_assoc,List.singleton_append] using
    sumBranches R (fun s => good (t ++ s))

theorem fstep (t : List (Fin 3)) (k : ℕ) :
    F t (k+1) = ∑ a, F (t ++ [a]) k := by
  simp only [← uniform]
  exact step t (fun _ => univ)

/-- A letter absent from the history is at least as good as any ternary digit,
given the rooted comparison at the same length. -/
theorem fresh_of (h₁ : H1) (h₂ : H2) {α : Type} (k : ℕ)
    (ih : ∀ (R : Fin k → Finset α), (∀ i, (R i).card = 3) → ∀ (t : List α) (e : α → Fin 3),
      (∀ a ∈ t, ∀ b ∈ t, e a = e b → a = b) → F (t.map e) k ≤ C t R)
    (S : Fin k → Finset α) (hs : ∀ i, (S i).card = 3) (t : List α) (e : α → Fin 3)
    (he : ∀ a ∈ t, ∀ b ∈ t, e a = e b → a = b) (a : α) (fresh : a ∉ t) (c : Fin 3) :
    F (t.map e ++ [c]) k ≤ C (t ++ [a]) S := by
  by_cases all : ∀ i, i ∈ t.map e
  · exact h₂ α t e a he all fresh c k S hs
  push Not at all
  obtain ⟨b,hb⟩ := all
  let d (x : α) := if x = a then b else e x
  have same : t.map d = t.map e := by
    apply List.map_inj_left.mpr
    intro x hx
    exact if_neg (show x ≠ a from fun eq => fresh (eq ▸ hx))
  have dis (x : α) (hx : x ∈ t) : e x ≠ b :=
    fun eq => hb (List.mem_map.mpr ⟨x,hx,eq⟩)
  have hd : ∀ x ∈ t ++ [a], ∀ y ∈ t ++ [a], d x = d y → x = y := by
    simp only [List.mem_append,List.mem_singleton]
    intro x hx y hy
    rcases hx with hx|hx <;> rcases hy with hy|hy
    · simpa [d,show x ≠ a from fun eq => fresh (eq ▸ hx),
        show y ≠ a from fun eq => fresh (eq ▸ hy)] using he x hx y hy
    · subst y
      simp [d,show x ≠ a from fun eq => fresh (eq ▸ hx),dis _ hx]
    · subst x
      simp [d,show y ≠ a from fun eq => fresh (eq ▸ hy),(dis _ hy).symm]
    · exact fun _ => hx.trans hy.symm
  have h := ih S hs (t ++ [a]) d hd
  have h₃ : d a = b := if_pos rfl
  rw [List.map_append,same,List.map_singleton,h₃] at h
  exact (new_digit (fun s => F s k) (bad k) (fun π s => renameCount π s k)
    (h₁ k) hb c).trans h

/-- The rooted comparison of the reduction. -/
theorem rooted (h₁ : H1) (h₂ : H2) {α : Type} (k : ℕ) (R : Fin k → Finset α)
    (hR : ∀ i, (R i).card = 3)
    (t : List α) (e : α → Fin 3) (he : ∀ a ∈ t, ∀ b ∈ t, e a = e b → a = b) :
    F (t.map e) k ≤ C t R := by
  induction k generalizing t e with
  | zero =>
    unfold F C
    apply card_le_card_of_injOn (fun _ i => Fin.elim0 i)
    · intro f hf
      refine mem_filter.mpr ⟨mem_univ _, ?_⟩
      have hg : good (t.map e) := by simpa using (mem_filter.mp hf).2
      change good (t ++ List.ofFn (fun i : Fin 0 => (Fin.elim0 i : ↥(R i)).val))
      simp only [List.ofFn_zero,List.append_nil]
      intro x u y hu et
      exact hg (x.map e) (u.map e) (y.map e) (by simpa) (by rw [et]; simp)
    · intro f _ g _ _
      exact funext fun i => Fin.elim0 i
  | succ k ih =>
    let A := R 0 ∩ t.toFinset
    let S (i : Fin k) := R i.succ
    have hs (i : Fin k) : (S i).card = 3 := hR _
    have used {a : α} (ha : a ∈ A) : a ∈ t :=
      List.mem_toFinset.mp (mem_inter.mp ha).2
    have hi : Set.InjOn e (A : Set α) :=
      fun _ ha _ hb => he _ (used ha) _ (used hb)
    rw [fstep, step]
    refine cover (hR 0) (show A ⊆ R 0 from inter_subset_left) hi
      (fun c => F (t.map e ++ [c]) k) (fun a => C (t ++ [a]) S) ?_ ?_
    · intro a ha
      have sub : t ++ [a] ⊆ t := by
        intro x hx
        rcases List.mem_append.mp hx with h|h
        · exact h
        simpa [List.mem_singleton.mp h] using used ha
      have h := ih S hs (t ++ [a]) e (fun x hx y hy => he x (sub hx) y (sub hy))
      simpa only [List.map_append,List.map_cons,List.map_nil] using h
    · intro a ha hn c
      have fresh : a ∉ t := fun h => hn (mem_inter.mpr ⟨ha,List.mem_toFinset.mpr h⟩)
      exact fresh_of h₁ h₂ k ih S hs t e he a fresh c

theorem fresh_bound (h₁ : H1) (h₂ : H2) {α : Type} (k : ℕ)
    (S : Fin k → Finset α) (hs : ∀ i, (S i).card = 3) (t : List α) (e : α → Fin 3)
    (he : ∀ a ∈ t, ∀ b ∈ t, e a = e b → a = b) (a : α) (fresh : a ∉ t) (c : Fin 3) :
    F (t.map e ++ [c]) k ≤ C (t ++ [a]) S :=
  fresh_of h₁ h₂ k (rooted h₁ h₂ k) S hs t e he a fresh c

/-- Equality along a ternary path. Fix a bijection `g` from the digits to a
set `B` with inverse `e`. Let the lists after a history `t` on `B` attain the
ternary count. Follow any square-free ternary continuation `f`. If the lists
before position `i` all equal `B`, then the letter preceding position `i` on
that path belongs to the list at `i`. -/
theorem path {α : Type} (h₁ : H1) (h₂ : H2) (B : Finset α) (g : Fin 3 → α) (e : α → Fin 3)
    (hg : ∀ x, g x ∈ B) (heg : ∀ x, e (g x) = x) (hge : ∀ a ∈ B, g (e a) = a) :
    ∀ (k : ℕ) (R : Fin k → Finset α), (∀ i, (R i).card = 3) → ∀ (t : List α),
      (∀ a ∈ t, a ∈ B) → C t R = F (t.map e) k →
      ∀ (f : Fin k → Fin 3), good (t.map e ++ List.ofFn f) →
      ∀ (i : Fin k), (∀ j : Fin k, j < i → R j = B) → 0 < t.length + i.val →
      ∀ p, (t ++ (List.ofFn f).map g)[t.length + i.val - 1]? = some p → p ∈ R i := by
  have ginj : Function.Injective g := fun x y h => by rw [← heg x, ← heg y, h]
  have einj : ∀ a ∈ B, ∀ b ∈ B, e a = e b → a = b := by
    intro a ha b hb hab
    rw [← hge a ha, ← hge b hb, hab]
  intro k
  induction k with
  | zero => intro R _ t _ _ f _ i; exact i.elim0
  | succ k ih =>
    intro R hR t ht heq f hf i hprev hpos p hp
    have he : ∀ a ∈ t, ∀ b ∈ t, e a = e b → a = b :=
      fun a ha b hb => einj a (ht a ha) b (ht b hb)
    let S (j : Fin k) := R j.succ
    have hs (j : Fin k) : (S j).card = 3 := hR _
    let V (a : α) := C (t ++ [a]) S
    let Rr (x : Fin 3) := F (t.map e ++ [x]) k
    have hsumV : C t R = ∑ a ∈ R 0, V a := step t R
    have hsumR : F (t.map e) (k+1) = ∑ x, Rr x := fstep _ _
    have hit : ∀ a ∈ B, Rr (e a) ≤ V a := by
      intro a ha
      have hmem : ∀ x ∈ t ++ [a], x ∈ B := by
        intro x hx
        rcases List.mem_append.mp hx with h | h
        · exact ht x h
        · rw [List.mem_singleton.mp h]; exact ha
      have h := rooted h₁ h₂ k S hs (t ++ [a]) e
        (fun x hx y hy => einj x (hmem x hx) y (hmem y hy))
      simpa only [List.map_append,List.map_cons,List.map_nil] using h
    have miss : ∀ a, a ∉ B → ∀ x, Rr x ≤ V a := fun a ha x =>
      fresh_bound h₁ h₂ k S hs t e he a (fun h => ha (ht a h)) x
    have tail : t.map e ++ [f 0] ++ List.ofFn (fun j : Fin k => f j.succ) =
        t.map e ++ List.ofFn f := by
      rw [List.ofFn_succ, List.append_assoc]; rfl
    rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i', rfl⟩
    · -- The repeated letter must be offered.
      simp only [Fin.val_zero, add_zero] at hpos hp
      rw [List.getElem?_append_left (by omega)] at hp
      by_contra hpR
      have hpt : p ∈ t := List.mem_of_getElem? hp
      have hpB : p ∈ B := ht p hpt
      have hfpos : 0 < Rr (f 0) := by
        change 0 < F (t.map e ++ [f 0]) k
        unfold F
        apply card_pos.mpr
        exact ⟨fun j => f j.succ, mem_filter.mpr ⟨mem_univ _, by rw [tail]; exact hf⟩⟩
      have hzero : Rr (e p) = 0 := by
        apply bad
        intro hgood
        have hlast : ∃ l, t = l ++ [p] := by
          refine ⟨t.take (t.length - 1), ?_⟩
          have h1 : t = t.take (t.length - 1) ++ t.drop (t.length - 1) :=
            (List.take_append_drop _ _).symm
          have h2 : t.drop (t.length - 1) = [p] := by
            apply List.ext_getElem?
            intro m
            rcases m with _ | m
            · simpa using hp
            · simp
              omega
          rw [h2] at h1
          exact h1
        obtain ⟨l, rfl⟩ := hlast
        exact hgood (l.map e) [e p] [] (by simp) (by simp)
      let Rr' (x : Fin 3) := if x = e p then Rr (f 0) else Rr x
      have key : ∑ x, Rr' x ≤ ∑ a ∈ R 0, V a := by
        refine cover (e := e) (hR 0) (show R 0 ∩ B ⊆ R 0 from inter_subset_left) ?_ Rr' V ?_ ?_
        · intro a ha b hb
          exact einj a (mem_inter.mp (mem_coe.mp ha)).2 b (mem_inter.mp (mem_coe.mp hb)).2
        · intro a ha
          have haB := (mem_inter.mp ha).2
          have hne : e a ≠ e p := by
            intro h
            apply hpR
            rw [← einj a haB p hpB h]
            exact (mem_inter.mp ha).1
          simp only [Rr', if_neg hne]
          exact hit a haB
        · intro a ha hn x
          have haB : a ∉ B := fun h => hn (mem_inter.mpr ⟨ha, h⟩)
          by_cases hx : x = e p
          · simp only [Rr', if_pos hx]
            exact miss a haB (f 0)
          · simp only [Rr', if_neg hx]
            exact miss a haB x
      have hsum' : ∑ x, Rr' x = ∑ x, Rr x + Rr (f 0) := by
        have hx : ∀ x, Rr' x = Rr x + if x = e p then Rr (f 0) else 0 := by
          intro x
          by_cases hx : x = e p
          · simp only [Rr', if_pos hx]
            rw [hx, hzero, zero_add]
          · simp only [Rr', if_neg hx, add_zero]
        rw [sum_congr rfl (fun x _ => hx x), sum_add_distrib, sum_ite_eq' univ (e p)]
        simp
      rw [hsum', ← hsumR, ← hsumV, heq] at key
      omega
    · -- All letters of `B` are offered, so equality passes to every child.
      have hR0 : R 0 = B := hprev 0 (Fin.succ_pos i')
      have hBcard : B.card = 3 := hR0 ▸ hR 0
      have hBimg : univ.image g = B := by
        apply eq_of_subset_of_card_le
        · intro a ha
          obtain ⟨x, _, rfl⟩ := mem_image.mp ha
          exact hg x
        · rw [card_image_of_injective _ ginj, hBcard]
          simp
      have hre : ∑ a ∈ B, Rr (e a) = ∑ x, Rr x := by
        rw [← hBimg, sum_image (fun x _ y _ h => ginj h)]
        exact sum_congr rfl (fun x _ => by rw [heg])
      have hEq : ∑ a ∈ B, V a = ∑ a ∈ B, Rr (e a) := by
        rw [hre, ← hsumR, ← heq, hsumV, hR0]
      have hterm : ∀ a ∈ B, V a = Rr (e a) := by
        intro a ha
        by_contra hne
        have hlt : Rr (e a) < V a := lt_of_le_of_ne (hit a ha) (Ne.symm hne)
        have := sum_lt_sum hit ⟨a, ha, hlt⟩
        omega
      have hchild : C (t ++ [g (f 0)]) S = F ((t ++ [g (f 0)]).map e) k := by
        have h := hterm _ (hg (f 0))
        simpa only [V, Rr, heg, List.map_append, List.map_cons, List.map_nil] using h
      have hgood' : good ((t ++ [g (f 0)]).map e ++ List.ofFn (fun j : Fin k => f j.succ)) := by
        rw [List.map_append, List.map_singleton, heg, tail]
        exact hf
      have hmem' : ∀ a ∈ t ++ [g (f 0)], a ∈ B := by
        intro x hx
        rcases List.mem_append.mp hx with h | h
        · exact ht x h
        · rw [List.mem_singleton.mp h]; exact hg _
      have hl : (t ++ [g (f 0)]) ++ (List.ofFn fun j : Fin k => f j.succ).map g =
          t ++ (List.ofFn f).map g := by
        rw [List.ofFn_succ, List.map_cons, List.append_assoc]; rfl
      refine ih S hs (t ++ [g (f 0)]) hmem' hchild (fun j => f j.succ) hgood' i' ?_ ?_ p ?_
      · intro j hj
        exact hprev j.succ (Fin.succ_lt_succ_iff.mpr hj)
      · simp
      · rw [hl]
        have hidx : (t ++ [g (f 0)]).length + i'.val - 1 = t.length + i'.succ.val - 1 := by
          simp
        rw [hidx]
        exact hp

/-- Thue's theorem in the catalogue definitions: ternary square-free words of
every length exist. -/
theorem ternaryCount_pos (n : ℕ) : 0 < ternaryCount n := by
  unfold ternaryCount
  refine card_pos.mpr ⟨fun i => Thue.thueWord i.val, mem_filter.mpr ⟨mem_univ _, ?_⟩⟩
  intro start len hlen _
  exact Thue.thueWord_squareFree start len hlen

/-- **Rigidity.** If fixed three-letter lists leave exactly as many square-free
words as one ternary alphabet does, then all the lists coincide. -/
theorem rigidity (h₁ : H1) (h₂ : H2) (n : ℕ) (hn : 1 ≤ n) (α : Type) (L : Fin n → Finset α)
    (hL : ∀ i, (L i).card = 3)
    (heq : listCount L = ternaryCount n) : ∀ i : Fin n, L i = L ⟨0, hn⟩ := by
  obtain ⟨a, b, c, hab, hac, hbc, hB⟩ := card_eq_three.mp (hL ⟨0, hn⟩)
  let g : Fin 3 → α := ![a, b, c]
  let e : α → Fin 3 := fun x => if x = a then 0 else if x = b then 1 else 2
  have hg : ∀ x, g x ∈ L ⟨0, hn⟩ := by
    intro x
    rw [hB]
    fin_cases x <;> simp [g]
  have heg : ∀ x, e (g x) = x := by
    intro x
    fin_cases x
    · simp [g, e]
    · simp [g, e, hab.symm]
    · simp [g, e, hac.symm, hbc.symm]
  have hge : ∀ q ∈ L ⟨0, hn⟩, g (e q) = q := by
    intro q hq
    rw [hB] at hq
    simp only [mem_insert, mem_singleton] at hq
    rcases hq with rfl | rfl | rfl
    · simp [g, e]
    · simp [g, e, hab.symm]
    · simp [g, e, hac.symm, hbc.symm]
  have heq' : C ([] : List α) L = F [] n := by
    simpa only [F,C,good,List.nil_append,good_ofFn_iff,ternaryCount,listCount] using heq
  obtain ⟨w, hw⟩ : ∃ w : Fin n → Fin 3, good (List.ofFn w) := by
    have hpos := ternaryCount_pos n
    unfold ternaryCount at hpos
    obtain ⟨w, hw⟩ := card_pos.mp hpos
    exact ⟨w, (good_ofFn_iff w).mpr (mem_filter.mp hw).2⟩
  have all : ∀ m : ℕ, ∀ i : Fin n, i.val = m → L i = L ⟨0, hn⟩ := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro i hi
      by_cases hm : m = 0
      · have h0 : i = ⟨0, hn⟩ := Fin.ext (by simp [hi, hm])
        rw [h0]
      · symm
        apply eq_of_subset_of_card_le
        · intro q hq
          have hlt : i.val - 1 < n := by omega
          let π : Equiv.Perm (Fin 3) := Equiv.swap (w ⟨i.val - 1, hlt⟩) (e q)
          let f : Fin n → Fin 3 := fun r => π (w r)
          have hf : good (([] : List α).map e ++ List.ofFn f) := by
            simp only [List.map_nil, List.nil_append]
            intro x u y hu he'
            apply hw (x.map π.symm) (u.map π.symm) (y.map π.symm) (by simpa using hu)
            have hwf : List.ofFn w = (List.ofFn f).map π.symm := by
              simp [f, List.map_ofFn, Function.comp_def]
            rw [hwf, he']
            simp
          have hfj : f ⟨i.val - 1, hlt⟩ = e q := Equiv.swap_apply_left _ _
          have hres := path h₁ h₂ (L ⟨0, hn⟩) g e hg heg hge n L hL [] (by simp) heq' f hf i
            (fun j hj => ih j.val (by omega) j rfl) (by simp; omega) q
          apply hres
          simp only [List.nil_append, List.length_nil, zero_add]
          have hidx : i.val - 1 < ((List.ofFn f).map g).length := by simp; omega
          rw [List.getElem?_eq_getElem hidx]
          simp only [List.getElem_map, List.getElem_ofFn]
          rw [hfj, hge q hq]
        · rw [hL i, hL ⟨0, hn⟩]
  exact fun i => all i.val i rfl

end SquareFreeRigidity

#print axioms SquareFreeRigidity.ternaryCount_pos
#print axioms SquareFreeRigidity.rigidity
