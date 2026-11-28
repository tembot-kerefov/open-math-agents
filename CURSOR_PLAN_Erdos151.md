# План формализации Erdős Problem 151 для Cursor

## Цель
Доказать в Lean:
```lean
theorem OMA.solution : type_of% @Erdos151.erdos_151 := by
  ...
```
без `sorry`.

## Структура доказательства

1. **База** (`n ≤ 39`)
   - Либо `native_decide` / вычислительная проверка (если разрешено),
   - либо оставить как аксиому с пометкой, что проверено вне Lean.

2. **Случай K₄-free + triangle-degree ≤ 3**
   - Построить 3-uniform гиперграф треугольников.
   - Доказать Property B (или использовать жадную 2-раскраску).
   - Получить triangle-free spanning subgraph F, пересекающий все максимальные клики.
   - Вывести `β(G) ≥ α(F) ≥ H n`.

3. **Случай K₄-free + высокая степень**
   - Показать, что edge-Folkman графы имеют `Δ ≥ H n` (или свести к Property B при низкой степени).

4. **Случай ω(G) ≥ 4**
   - Индукция.
   - Если `H n = H (n-1)`, удалить 1 вершину из максимальной клики.
   - Если `H n = H (n-1) + 1`, удалить 2 вершины.
   - Использовать `τ(G) ≤ τ(G') + 1` (или +0 при удалении двух).

## Порядок работы в Cursor
1. `tools/oma.sh setup` (если ещё не сделано).
2. Открыть `proofs/Erdos151.erdos_151.lean`.
3. Начать с леммы `base_le_39` или с определения `cliqueTransversalNumber`, если его нет.
4. Писать по одной лемме, компилировать, исправлять.
5. В конце `tools/oma.sh check Erdos151.erdos_151 && tools/oma.sh submit Erdos151.erdos_151`.

## Полезные импорты
```lean
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.Basic
```

## Важно
- Не использовать `sorry` в финальной версии.
- Не менять upstream-декларацию.
- Credit: @tembot-kerefov
